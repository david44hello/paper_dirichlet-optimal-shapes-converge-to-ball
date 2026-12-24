-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Bessel
public import OptimalBalls.RieszMean

/-! # Eigenvalues of the Dirichlet Laplacian: the variational principle for finite families -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

local notation:max "cj" => starRingEnd ℂ

section Abs

open Module (finrank)

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

private lemma spec₀ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    (A : X → X →ₗ[ℂ] ℂ) (hA : ∀ u w, A u w = cj (A w u)) {n : ℕ}
    (hn : finrank ℂ X = n) :
    ∃ (v : Fin n → X) (μ : Fin n → ℝ), Monotone μ ∧ (∀ k l, inner ℂ (v k) (v l) = if k = l then (1 : ℂ) else 0) ∧
      ∀ k l, A (v k) (v l) = if k = l then (μ k : ℂ) else 0 := by
  let e := stdOrthonormalBasis ℂ X
  let T : X →ₗ[ℂ] X := ∑ i, (A (e i)).smulRight (e i)
  have hT : ∀ u w : X, inner ℂ u (T w) = A u w := by
    intro u w
    have h1 : T w = ∑ i, A (e i) w • e i := by
      simp only [T, LinearMap.sum_apply, LinearMap.smulRight_apply]
    have h2 := congrArg (A w) (e.sum_repr' u)
    rw [map_sum] at h2
    simp only [map_smul, smul_eq_mul] at h2
    rw [h1, inner_sum, hA u w, ← h2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, map_mul, ← hA (e i) w, inner_conj_symm, mul_comm]
  have hs : T.IsSymmetric := by
    intro u w
    rw [hT u w, ← inner_conj_symm (T u) w, hT w u, ← hA u w]
  have hf : ∀ k l, inner ℂ (hs.eigenvectorBasis hn k) (hs.eigenvectorBasis hn l) =
      if k = l then (1 : ℂ) else 0 := orthonormal_iff_ite.1 (hs.eigenvectorBasis hn).orthonormal
  have hf' : ∀ k l : Fin n, inner ℂ (hs.eigenvectorBasis hn k.rev) (hs.eigenvectorBasis hn l.rev) =
      if k = l then (1 : ℂ) else 0 := by
    intro k l
    rw [hf]
    by_cases hkl : k = l
    · rw [if_pos hkl, if_pos (congrArg Fin.rev hkl)]
    · rw [if_neg hkl, if_neg fun h => hkl (Fin.rev_inj.1 h)]
  refine ⟨fun k => hs.eigenvectorBasis hn k.rev, fun k => hs.eigenvalues hn k.rev,
    fun k l h => hs.eigenvalues_antitone hn (Fin.rev_le_rev.2 h), hf', fun k l => ?_⟩
  change A (hs.eigenvectorBasis hn k.rev) (hs.eigenvectorBasis hn l.rev) = _
  rw [← hT, hs.apply_eigenvectorBasis, inner_smul_right, hf']
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl, if_pos rfl, mul_one]
    rfl
  · rw [if_neg hkl, if_neg hkl, mul_zero]

private lemma spec [FiniteDimensional ℂ X] (B A : X → X →ₗ[ℂ] ℂ)
    (hB : ∀ u w, B u w = cj (B w u)) (hA : ∀ u w, A u w = cj (A w u))
    (pos : ∀ u, u ≠ 0 → 0 < (B u u).re) {n : ℕ} (hn : finrank ℂ X = n) :
    ∃ (v : Fin n → X) (μ : Fin n → ℝ), Monotone μ ∧ (∀ k l, B (v k) (v l) = if k = l then 1 else 0) ∧
      ∀ k l, A (v k) (v l) = if k = l then (μ k : ℂ) else 0 := by
  letI c : InnerProductSpace.Core ℂ X :=
    { inner := fun u w => B u w
      conj_inner_symm := fun u w => (hB u w).symm
      re_inner_nonneg := fun u => by
        change 0 ≤ (B u u).re
        rcases eq_or_ne u 0 with hu | hu
        · rw [hu, map_zero, Complex.zero_re]
        · exact (pos u hu).le
      add_left := fun u w z => by
        change B (u + w) z = B u z + B w z
        rw [hB (u + w) z, map_add, map_add, ← hB, ← hB]
      smul_left := fun u w r => by
        change B (r • u) w = cj r * B u w
        rw [hB (r • u) w, map_smul, smul_eq_mul, map_mul, ← hB]
      definite := fun u h => by
        by_contra hu
        have h1 := pos u hu
        have h2 : B u u = 0 := h
        rw [h2, Complex.zero_re] at h1
        exact lt_irrefl _ h1 }
  letI : NormedAddCommGroup X := c.toNormedAddCommGroup
  letI : InnerProductSpace ℂ X := InnerProductSpace.ofCore c.toCore
  exact spec₀ A hA hn

private structure Frm (B A : X → X →ₗ[ℂ] ℂ) : Prop where
  hB : ∀ u w, B u w = cj (B w u)
  hA : ∀ u w, A u w = cj (A w u)
  pos : ∀ u, u ≠ 0 → 0 < (B u u).re
  nn : ∀ u, 0 ≤ (A u u).re
  dim : ∀ n : ℕ, ∃ f : Fin n → X, LinearIndependent ℂ f

private def SS (B A : X → X →ₗ[ℂ] ℂ) (k : ℕ) : Set ℝ :=
  {m | ∃ V : Submodule ℂ X, finrank ℂ V = k + 1 ∧ ∀ u ∈ V, (A u u).re ≤ m * (B u u).re}

private lemma coef {B : X → X →ₗ[ℂ] ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → X}
    (h : ∀ k l, B (v k) (v l) = if k = l then 1 else 0) (c : ι → ℂ) (j : ι) :
    B (v j) (∑ k, c k • v k) = c j := by
  simp [map_sum, h]

private lemma ortho_li {B : X → X →ₗ[ℂ] ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → X}
    (h : ∀ k l, B (v k) (v l) = if k = l then 1 else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have := coef h g j
  rw [hg, map_zero] at this
  exact this.symm

private lemma quad {Q : X → X →ₗ[ℂ] ℂ} (hQ : ∀ u w, Q u w = cj (Q w u))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → X} {μ : ι → ℝ}
    (h : ∀ k l, Q (v k) (v l) = if k = l then (μ k : ℂ) else 0) (c : ι → ℂ) :
    (Q (∑ k, c k • v k) (∑ k, c k • v k)).re = ∑ k, μ k * ‖c k‖ ^ 2 := by
  have h1 : ∀ j, Q (∑ k, c k • v k) (v j) = cj (c j) * μ j := by
    intro j
    rw [hQ, map_sum]
    simp [h]
  rw [map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, h1, smul_eq_mul, ← mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm]

private lemma quadB {Q : X → X →ₗ[ℂ] ℂ} (hQ : ∀ u w, Q u w = cj (Q w u))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → X}
    (h : ∀ k l, Q (v k) (v l) = if k = l then 1 else 0) (c : ι → ℂ) :
    (Q (∑ k, c k • v k) (∑ k, c k • v k)).re = ∑ k, ‖c k‖ ^ 2 := by
  refine (quad (μ := fun _ => 1) hQ (v := v) (by simpa using h) c).trans ?_
  simp only [one_mul]

variable {B A : X → X →ₗ[ℂ] ℂ}

private lemma Frm.diag (F : Frm B A) (V : Submodule ℂ X) [FiniteDimensional ℂ V] {n : ℕ}
    (hn : finrank ℂ V = n) :
    ∃ (v : Fin n → X) (μ : Fin n → ℝ), Monotone μ ∧ (∀ k l, B (v k) (v l) = if k = l then 1 else 0) ∧
      (∀ k l, A (v k) (v l) = if k = l then (μ k : ℂ) else 0) ∧ Submodule.span ℂ (range v) = V := by
  obtain ⟨v, μ, h1, h2, h3⟩ := spec (X := V) (fun u => (B u).comp V.subtype) (fun u => (A u).comp V.subtype)
    (fun u w => F.hB u w) (fun u w => F.hA u w)
    (fun u hu => F.pos u (by simpa using hu)) hn
  have h2' : ∀ k l, B (v k : X) (v l : X) = if k = l then 1 else 0 := h2
  refine ⟨fun k => (v k : X), μ, h1, h2', h3, ?_⟩
  have hle : Submodule.span ℂ (range fun k => (v k : X)) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact (v k).2
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_span_eq_card (ortho_li h2'), hn, Fintype.card_fin]

private lemma Frm.nonneg (F : Frm B A) {k : ℕ} {m : ℝ} (hm : m ∈ SS B A k) : 0 ≤ m := by
  obtain ⟨V, hV, h⟩ := hm
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have h1 := F.pos u (by simpa using hu)
  have h2 := F.nn u
  have h3 := h u u.2
  by_contra hneg
  have := mul_neg_of_neg_of_pos (not_le.1 hneg) h1
  linarith

private lemma Frm.bdd (F : Frm B A) (k : ℕ) : BddBelow (SS B A k) := ⟨0, fun _ hm => F.nonneg hm⟩

private lemma Frm.mem (F : Frm B A) {n : ℕ} {v : Fin n → X} {μ : Fin n → ℝ} (hμ : Monotone μ)
    (h1 : ∀ k l, B (v k) (v l) = if k = l then 1 else 0)
    (h2 : ∀ k l, A (v k) (v l) = if k = l then (μ k : ℂ) else 0) (k : Fin n) : μ k ∈ SS B A k := by
  have hk : (k : ℕ) + 1 ≤ n := k.2
  let e : Fin ((k : ℕ) + 1) → Fin n := Fin.castLE hk
  have he : ∀ i j, e i = e j ↔ i = j := fun i j => (Fin.castLE_injective hk).eq_iff
  have h1' : ∀ i j, B (v (e i)) (v (e j)) = if i = j then 1 else 0 := by
    intro i j
    rw [h1]
    exact if_congr (he i j) rfl rfl
  have h2' : ∀ i j, A (v (e i)) (v (e j)) = if i = j then (μ (e i) : ℂ) else 0 := by
    intro i j
    rw [h2]
    exact if_congr (he i j) rfl rfl
  refine ⟨Submodule.span ℂ (range fun i => v (e i)), ?_, ?_⟩
  · rw [finrank_span_eq_card (ortho_li h1'), Fintype.card_fin]
  · intro u hu
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
    rw [quad F.hA h2', quadB F.hB h1', Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (hμ (Fin.le_def.2 (Nat.lt_succ_iff.1 i.2))) (sq_nonneg _)

private lemma Frm.sInf_le (F : Frm B A) {n : ℕ} {v : Fin n → X} {μ : Fin n → ℝ} (hμ : Monotone μ)
    (h1 : ∀ k l, B (v k) (v l) = if k = l then 1 else 0)
    (h2 : ∀ k l, A (v k) (v l) = if k = l then (μ k : ℂ) else 0) (k : Fin n) : sInf (SS B A k) ≤ μ k :=
  csInf_le (F.bdd k) (F.mem hμ h1 h2 k)

private lemma Frm.nonempty (F : Frm B A) (k : ℕ) : (SS B A k).Nonempty := by
  obtain ⟨f, hf⟩ := F.dim (k + 1)
  have hV := finrank_span_eq_card hf
  rw [Fintype.card_fin] at hV
  have : FiniteDimensional ℂ (Submodule.span ℂ (range f)) := Module.finite_of_finrank_pos (by omega)
  obtain ⟨v, μ, h0, h1, h2, -⟩ := F.diag _ hV
  exact ⟨_, F.mem h0 h1 h2 (Fin.last k)⟩

private lemma SS_anti {k l : ℕ} (hkl : k ≤ l) : SS B A l ⊆ SS B A k := by
  rintro m ⟨V, hV, h⟩
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := V) (n := k + 1) (by omega)
  have hf' : LinearIndependent ℂ (fun i => (f i : X)) := hf.map' V.subtype V.ker_subtype
  refine ⟨Submodule.span ℂ (range fun i => (f i : X)), ?_, fun u hu => h u ?_⟩
  · rw [finrank_span_eq_card hf', Fintype.card_fin]
  · refine (Submodule.span_le.2 ?_) hu
    rintro _ ⟨i, rfl⟩
    exact (f i).2

private lemma Frm.mono (F : Frm B A) : Monotone fun k => sInf (SS B A k) := fun _ l h =>
  csInf_le_csInf (F.bdd _) (F.nonempty l) (SS_anti h)

private lemma Frm.large (F : Frm B A) (C : ℝ → ℝ)
    (hC : ∀ (θ : ℝ) (n : ℕ) (v : Fin n → X), (∀ k l, B (v k) (v l) = if k = l then 1 else 0) →
      ∑ l, (θ - (A (v l) (v l)).re) ≤ C θ) (lam : ℝ) :
    ∃ N : ℕ, ∀ k, N ≤ k → lam ≤ sInf (SS B A k) := by
  have hm' : 0 < max lam 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (C (2 * max lam 1) / max lam 1)
  rw [div_lt_iff₀ hm'] at hN
  refine ⟨N, fun k hk => le_csInf (F.nonempty k) fun m hm => ?_⟩
  by_contra hlt
  have hlt := not_le.1 hlt
  obtain ⟨V, hV, h⟩ := hm
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨v, μ, h0, h1, h2, h3⟩ := F.diag V hV
  have hle := hC (2 * max lam 1) _ v h1
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin (k + 1))),
      max lam 1 ≤ 2 * max lam 1 - (A (v l) (v l)).re := by
    intro l _
    have h4 := h (v l) (h3.le (Submodule.subset_span (mem_range_self l)))
    have h5 : (B (v l) (v l)).re = 1 := by simp [h1]
    rw [h5, mul_one] at h4
    have := le_max_left lam 1
    linarith
  have hs := Finset.card_nsmul_le_sum _ _ _ hterm
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hk' : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk.trans (Nat.le_succ k)
  have := mul_le_mul_of_nonneg_right hk' hm'.le
  linarith

private lemma Frm.upper (F : Frm B A) {ι : Type*} [Fintype ι] (G : ι → X)
    (hG : ∀ h : X, ∑ l, ‖B (G l) h‖ ^ 2 ≤ (B h h).re) (θ : ℝ) :
    ∃ n : ℕ, ∀ N, n ≤ N → ∑ l, (θ * (B (G l) (G l)).re - (A (G l) (G l)).re) ≤
      ∑ k ∈ Finset.range N, max (θ - sInf (SS B A k)) 0 := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (range G)) :=
    FiniteDimensional.span_of_finite ℂ (finite_range G)
  obtain ⟨n, hn⟩ : ∃ n, finrank ℂ (Submodule.span ℂ (range G)) = n := ⟨_, rfl⟩
  obtain ⟨v, μ, h0, h1, h2, h3⟩ := F.diag _ hn
  refine ⟨n, fun N hN => ?_⟩
  have hc : ∀ l, ∃ c : Fin n → ℂ, ∑ k, c k • v k = G l := fun l =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h3.ge (Submodule.subset_span (mem_range_self l)))
  choose c hc using hc
  have hcn : ∀ l k, ‖c l k‖ = ‖B (G l) (v k)‖ := by
    intro l k
    rw [F.hB, RCLike.norm_conj, ← hc l, coef h1]
  have hp : ∀ k, ∑ l, ‖c l k‖ ^ 2 ≤ 1 := by
    intro k
    have := hG (v k)
    have h6 : (B (v k) (v k)).re = 1 := by simp [h1]
    rw [h6] at this
    simpa only [hcn] using this
  calc ∑ l, (θ * (B (G l) (G l)).re - (A (G l) (G l)).re)
      = ∑ l, ∑ k, (θ - μ k) * ‖c l k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← hc l, quad F.hA h2, quadB F.hB h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, (θ - μ k) * ∑ l, ‖c l k‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    _ ≤ ∑ k : Fin n, max (θ - sInf (SS B A k)) 0 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hnn : 0 ≤ ∑ l, ‖c l k‖ ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
        have h5 : θ - μ k ≤ max (θ - sInf (SS B A k)) 0 :=
          le_trans (by linarith [F.sInf_le h0 h1 h2 k]) (le_max_left _ _)
        calc _ ≤ max (θ - sInf (SS B A k)) 0 * ∑ l, ‖c l k‖ ^ 2 := mul_le_mul_of_nonneg_right h5 hnn
          _ ≤ max (θ - sInf (SS B A k)) 0 * 1 := mul_le_mul_of_nonneg_left (hp k) (le_max_right _ _)
          _ = _ := mul_one _
    _ = ∑ k ∈ Finset.range n, max (θ - sInf (SS B A k)) 0 :=
        (Finset.sum_range fun k => max (θ - sInf (SS B A k)) 0).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun _ _ _ => le_max_right _ _

private lemma Frm.le_of_subspace (F : Frm B A) {n : ℕ} {v : Fin n → X} {μ : Fin n → ℝ} (hμ : Monotone μ)
    (h1 : ∀ k l, B (v k) (v l) = if k = l then 1 else 0)
    (h2 : ∀ k l, A (v k) (v l) = if k = l then (μ k : ℂ) else 0) (k : Fin n) {W : Submodule ℂ X}
    (hW : finrank ℂ W = (k : ℕ) + 1) (hle : W ≤ Submodule.span ℂ (range v)) {m : ℝ}
    (h : ∀ u ∈ W, (A u u).re ≤ m * (B u u).re) : μ k ≤ m := by
  have : FiniteDimensional ℂ W := Module.finite_of_finrank_pos (by omega)
  let f : W →ₗ[ℂ] (Fin (k : ℕ) → ℂ) :=
    LinearMap.pi fun j => (B (v (Fin.castLE k.2.le j))).comp W.subtype
  have hf : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [hW])
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  have hu' : ∀ j : Fin (k : ℕ), B (v (Fin.castLE k.2.le j)) (u : X) = 0 := fun j =>
    congrFun (LinearMap.mem_ker.1 hu) j
  have hpos := F.pos u (by simpa using hu0)
  have hen := h u u.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hle u.2)
  have hc0 : ∀ i : Fin n, i < k → c i = 0 := by
    intro i hi
    have := hu' ⟨i, hi⟩
    rw [← hc] at this
    exact (coef h1 c i).symm.trans this
  have hlow : μ k * (B (u : X) (u : X)).re ≤ (A (u : X) (u : X)).re := by
    rw [← hc, quad F.hA h2, quadB F.hB h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases lt_or_ge i k with hi | hi
    · simp [hc0 i hi]
    · exact mul_le_mul_of_nonneg_right (hμ hi) (sq_nonneg _)
  exact le_of_mul_le_mul_right (hlow.trans hen) hpos

private lemma Frm.nearly (F : Frm B A) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (v : Fin n → X), (∀ k l, B (v k) (v l) = if k = l then 1 else 0) ∧
      ∀ θ : ℝ, ∑ k ∈ Finset.range N, max (θ - sInf (SS B A k)) 0 ≤
        ∑ k, max (θ - (A (v k) (v k)).re) 0 + ε := by
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hδ : 0 < ε / (N + 1) := div_pos hε hN1
  have hex : ∀ k : Fin N, ∃ m ∈ SS B A k, m < sInf (SS B A k) + ε / (N + 1) := fun k =>
    exists_lt_of_csInf_lt (F.nonempty k) (by linarith)
  choose m hm hlt using hex
  have hm' : ∀ k : Fin N, ∃ V : Submodule ℂ X, finrank ℂ V = (k : ℕ) + 1 ∧
      ∀ u ∈ V, (A u u).re ≤ m k * (B u u).re := hm
  choose V hV hVm using hm'
  have hfin : ∀ k, FiniteDimensional ℂ (V k) := fun k =>
    Module.finite_of_finrank_pos (by rw [hV]; omega)
  have hfd : FiniteDimensional ℂ (⨆ k, V k : Submodule ℂ X) := Submodule.finiteDimensional_iSup V
  obtain ⟨n, hn⟩ : ∃ n, finrank ℂ (⨆ k, V k : Submodule ℂ X) = n := ⟨_, rfl⟩
  obtain ⟨v, μ, h0, h1, h2, h3⟩ := F.diag _ hn
  have hNn : N ≤ n := by
    rcases Nat.eq_zero_or_pos N with h | h
    · omega
    · have h4 := (hV ⟨N - 1, by omega⟩).symm.le.trans (Submodule.finrank_mono (le_iSup V _))
      rw [hn] at h4
      change N - 1 + 1 ≤ n at h4
      omega
  refine ⟨_, v, h1, fun θ => ?_⟩
  have hA : ∀ k, (A (v k) (v k)).re = μ k := fun k => by simp [h2]
  simp only [hA]
  have hμ : ∀ k : Fin N, μ (Fin.castLE hNn k) ≤ m k := fun k =>
    F.le_of_subspace h0 h1 h2 (Fin.castLE hNn k) (hV k) ((le_iSup V k).trans h3.ge) (hVm k)
  have hsub : ∑ k : Fin N, max (θ - μ (Fin.castLE hNn k)) 0 ≤ ∑ k, max (θ - μ k) 0 := by
    have : ∑ k : Fin N, max (θ - μ (Fin.castLE hNn k)) 0 =
        ∑ k ∈ Finset.univ.map (Fin.castLEEmb hNn), max (θ - μ k) 0 :=
      (Finset.sum_map Finset.univ (Fin.castLEEmb hNn) fun k => max (θ - μ k) 0).symm
    rw [this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_right _ _
  have hNδ : (N : ℝ) * (ε / (N + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hN1]
    linarith
  calc ∑ k ∈ Finset.range N, max (θ - sInf (SS B A k)) 0
      = ∑ k : Fin N, max (θ - sInf (SS B A k)) 0 := Finset.sum_range _
    _ ≤ ∑ k : Fin N, (max (θ - μ (Fin.castLE hNn k)) 0 + ε / (N + 1)) := by
        refine Finset.sum_le_sum fun k _ => max_le ?_ ?_
        · have := hμ k
          have := hlt k
          have := le_max_left (θ - μ (Fin.castLE hNn k)) 0
          linarith
        · have := le_max_right (θ - μ (Fin.castLE hNn k)) 0
          linarith
    _ = ∑ k : Fin N, max (θ - μ (Fin.castLE hNn k)) 0 + N * (ε / (N + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := add_le_add hsub hNδ

private lemma sum_max_le {n : ℕ} (a : Fin n → ℝ) (C : ℝ)
    (h : ∀ s : Finset (Fin n), ∑ k : s, a k ≤ C) : ∑ k, max (a k) 0 ≤ C := by
  classical
  refine le_trans (le_of_eq ?_) (h (Finset.univ.filter fun k => 0 < a k))
  rw [Finset.sum_coe_sort _ a, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · exact max_eq_left hk.le
  · exact max_eq_right (not_lt.1 hk)

end Abs

variable {d : ℕ}

section Forms

variable {Ω : Set (E d)} {u w : E d → ℂ}

private lemma tf : u ∈ testFunctions Ω ↔ ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω := Iff.rfl

private lemma tf_diff (hu : u ∈ testFunctions Ω) : Differentiable ℝ u :=
  (tf.1 hu).1.differentiable (by simp)

private lemma pd_cont (hu : u ∈ testFunctions Ω) (i : Fin d) : Continuous (pd i u) :=
  ((tf.1 hu).1.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma pd_supp (hu : u ∈ testFunctions Ω) (i : Fin d) : HasCompactSupport (pd i u) :=
  HasCompactSupport.fderiv_apply ℝ (tf.1 hu).2.1 (EuclideanSpace.single i 1)

private lemma pd_add' (hu : u ∈ testFunctions Ω) (hw : w ∈ testFunctions Ω) (i : Fin d) :
    pd i (u + w) = pd i u + pd i w := by
  funext x
  change fderiv ℝ (u + w) x _ = fderiv ℝ u x _ + fderiv ℝ w x _
  rw [fderiv_add (tf_diff hu x) (tf_diff hw x)]
  rfl

private lemma pd_smul' (hu : u ∈ testFunctions Ω) (c : ℂ) (i : Fin d) : pd i (c • u) = c • pd i u := by
  funext x
  change fderiv ℝ (c • u) x _ = c • fderiv ℝ u x _
  rw [fderiv_const_smul (tf_diff hu x) c]
  rfl

private lemma ip_int (hu : Continuous u) (hw : Continuous w) (hc : HasCompactSupport w) :
    Integrable fun x => cj (u x) * w x := by
  refine Continuous.integrable_of_hasCompactSupport ((Complex.continuous_conj.comp hu).mul hw) ?_
  exact HasCompactSupport.mul_left (f := fun x => cj (u x)) hc

private lemma ip_add' {z : E d → ℂ} (hu : Continuous u) (hw : Continuous w) (hc : HasCompactSupport w)
    (hz : Continuous z) (hc' : HasCompactSupport z) : ip u (w + z) = ip u w + ip u z := by
  unfold ip
  rw [← integral_add (ip_int hu hw hc) (ip_int hu hz hc')]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change cj (u x) * (w x + z x) = _
  exact mul_add _ _ _

private lemma ip_smul' (c : ℂ) : ip u (c • w) = c * ip u w := by
  unfold ip
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change cj (u x) * (c * w x) = c * (cj (u x) * w x)
  ring

private lemma ip_conj' (u w : E d → ℂ) : ip u w = cj (ip w u) := by
  unfold ip
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change cj (u x) * w x = cj (cj (w x) * u x)
  rw [map_mul, Complex.conj_conj, mul_comm]

private lemma ip_self' (u : E d → ℂ) : (ip u u).re = mass u := by
  have : ip u u = ((mass u : ℝ) : ℂ) := by
    unfold ip mass
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change cj (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ)
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, Complex.ofReal_re]

private lemma sq_int (hu : Continuous u) (hc : HasCompactSupport u) : Integrable fun x => ‖u x‖ ^ 2 := by
  refine Continuous.integrable_of_hasCompactSupport (hu.norm.pow 2) ?_
  exact hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)

private lemma energy_sum (hu : u ∈ testFunctions Ω) : energy u = ∑ i, mass (pd i u) := by
  unfold energy gradSq mass
  exact integral_finsetSum _ fun i _ => sq_int (pd_cont hu i) (pd_supp hu i)

variable (Ω) in
private def BB (u : testFunctions Ω) : testFunctions Ω →ₗ[ℂ] ℂ where
  toFun w := ip u.1 w.1
  map_add' w z := by
    change ip u.1 (w.1 + z.1) = ip u.1 w.1 + ip u.1 z.1
    exact ip_add' (tf.1 u.2).1.continuous (tf.1 w.2).1.continuous (tf.1 w.2).2.1 (tf.1 z.2).1.continuous (tf.1 z.2).2.1
  map_smul' c _ := ip_smul' c

variable (Ω) in
private def AA (u : testFunctions Ω) : testFunctions Ω →ₗ[ℂ] ℂ where
  toFun w := ∑ i, ip (pd i u.1) (pd i w.1)
  map_add' w z := by
    change ∑ i, ip (pd i u.1) (pd i (w.1 + z.1)) = ∑ i, ip (pd i u.1) (pd i w.1) + ∑ i, ip (pd i u.1) (pd i z.1)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_add' w.2 z.2]
    exact ip_add' (pd_cont u.2 i) (pd_cont w.2 i) (pd_supp w.2 i) (pd_cont z.2 i) (pd_supp z.2 i)
  map_smul' c w := by
    change ∑ i, ip (pd i u.1) (pd i (c • w.1)) = c * ∑ i, ip (pd i u.1) (pd i w.1)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_smul' w.2]
    exact ip_smul' c

private lemma BB_re (u : testFunctions Ω) : (BB Ω u u).re = mass u.1 := ip_self' _

private lemma AA_re (u : testFunctions Ω) : (AA Ω u u).re = energy u.1 := by
  change (∑ i, ip (pd i u.1) (pd i u.1)).re = _
  rw [Complex.re_sum, energy_sum u.2]
  exact Finset.sum_congr rfl fun i _ => ip_self' _

private lemma dim_inf (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (n : ℕ) :
    ∃ f : Fin n → testFunctions Ω, LinearIndependent ℂ f := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hnt : Nontrivial (E d) := by
    refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h => ?_⟩
    have := congrArg (fun z : E d => z ⟨0, hd⟩) h
    simp at this
  have hnb : NeBot (𝓝[≠] x₀) := Module.punctured_nhds_neBot ℝ (E d) x₀
  have hinf : Ω.Infinite := infinite_of_mem_nhds x₀ (hΩ.mem_nhds hx₀)
  let p : ℕ ↪ Ω := Set.Infinite.natEmbedding Ω hinf
  have hp : ∀ i j : Fin n, (p i : E d) = p j → i = j := fun i j h =>
    Fin.ext (p.injective (Subtype.ext h))
  have hex : ∀ i : Fin n, ∃ g : E d → ℝ, tsupport g ⊆ Ω ∩ (⋃ j ∈ {j : Fin n | j ≠ i}, {(p j : E d)})ᶜ ∧
      HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ g (p i) = 1 := by
    intro i
    have hcl : IsClosed (⋃ j ∈ {j : Fin n | j ≠ i}, {(p j : E d)}) :=
      (Set.toFinite {j : Fin n | j ≠ i}).isClosed_biUnion fun _ _ => isClosed_singleton
    have hmem : (p i : E d) ∈ Ω ∩ (⋃ j ∈ {j : Fin n | j ≠ i}, {(p j : E d)})ᶜ := by
      refine ⟨(p i).2, fun h => ?_⟩
      obtain ⟨j, hj, hij⟩ := mem_iUnion₂.1 h
      exact hj (hp i j hij).symm
    obtain ⟨g, h1, h2, h3, -, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      ((hΩ.inter hcl.isOpen_compl).mem_nhds hmem)
    exact ⟨g, h1, h2, h3, h5⟩
  choose g h1 h2 h3 h5 using hex
  have h0 : ∀ i j : Fin n, j ≠ i → g i (p j) = 0 := by
    intro i j hj
    by_contra hne
    exact (h1 i (subset_tsupport _ hne)).2 (mem_iUnion₂.2 ⟨j, hj, rfl⟩)
  have hmem : ∀ i, (fun x => ((g i x : ℝ) : ℂ)) ∈ testFunctions Ω := by
    intro i
    refine tf.2 ⟨Complex.ofRealCLM.contDiff.comp (h3 i), ?_, ?_⟩
    · exact (h2 i).comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
    · exact (tsupport_comp_subset (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero (g i)).trans
        ((h1 i).trans inter_subset_left)
  refine ⟨fun i => ⟨_, hmem i⟩, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h6 := congrFun (congrArg (Subtype.val) hc) (p j : E d)
  rw [Submodule.coe_sum, Finset.sum_apply] at h6
  rw [Finset.sum_eq_single j] at h6
  · have h7 : c j * ((g j (p j) : ℝ) : ℂ) = 0 := h6
    rw [h5, Complex.ofReal_one, mul_one] at h7
    exact h7
  · intro i _ hij
    change c i * ((g i (p j) : ℝ) : ℂ) = 0
    rw [h0 i j hij.symm, Complex.ofReal_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

private lemma frm (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) : Frm (BB Ω) (AA Ω) where
  hB _ _ := ip_conj' _ _
  hA u w := by
    change ∑ i, ip (pd i u.1) (pd i w.1) = cj (∑ i, ip (pd i w.1) (pd i u.1))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => ip_conj' _ _
  pos u hu := by
    rw [BB_re]
    have h : u.1 ≠ 0 := fun h => hu (Subtype.ext h)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    have hx' : u.1 x ≠ 0 := hx
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x)
      ((tf.1 u.2).1.continuous.norm.pow 2) ((tf.1 u.2).2.1.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
      (fun _ => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.2 hx'))
  nn u := by
    rw [AA_re]
    exact integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  dim := dim_inf hd hΩ hne

private lemma ev_eq (Ω : Set (E d)) (k : ℕ) : dirichletEigenvalue Ω k = sInf (SS (BB Ω) (AA Ω) k) := by
  unfold dirichletEigenvalue SS
  congr 1
  apply Set.Subset.antisymm
  · rintro m ⟨V, hV, hk, h⟩
    refine ⟨V.comap (testFunctions Ω).subtype, ?_, fun u hu => ?_⟩
    · rw [(Submodule.comapSubtypeEquivOfLe hV).finrank_eq, hk]
    · rw [AA_re, BB_re]
      exact h _ hu
  · rintro m ⟨V, hk, h⟩
    refine ⟨V.map (testFunctions Ω).subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
    · rw [← (Submodule.equivMapOfInjective (testFunctions Ω).subtype
        (Submodule.injective_subtype _) V).finrank_eq, hk]
    · rintro _ ⟨u, hu, rfl⟩
      have := h u hu
      rw [AA_re, BB_re] at this
      exact this

private lemma riesz_eq {θ : ℝ} {N : ℕ} (h : ∀ k, N ≤ k → θ ≤ dirichletEigenvalue Ω k) :
    rieszMean 1 Ω θ = ∑ k ∈ Finset.range N, max (θ - sInf (SS (BB Ω) (AA Ω) k)) 0 := by
  simp only [rieszMean_eq_tsum]
  rw [tsum_eq_sum (s := Finset.range N)]
  · exact Finset.sum_congr rfl fun k _ => by rw [Real.rpow_one, ev_eq]
  · intro k hk
    have := h k (not_lt.1 fun h' => hk (Finset.mem_range.2 h'))
    rw [Real.rpow_one]
    exact max_eq_right (by linarith)

private lemma orth_iff {ι : Type} [DecidableEq ι] {v : ι → E d → ℂ}
    (h : ∀ k l, ip (v k) (v l) = if k = l then 1 else 0) (k l : ι) :
    ip (v k) (v l) = Set.indicator {k} (fun _ => 1) l := by
  rw [h]
  by_cases hkl : k = l
  · subst hkl
    simp
  · have : l ∉ ({k} : Set ι) := fun h' => hkl (mem_singleton_iff.1 h').symm
    rw [Set.indicator_of_notMem this, if_neg hkl]

private lemma trace_orth (hΩ : IsOpen Ω) (hvol : volume Ω ≠ ⊤) {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → E d → ℂ} (hv : ∀ k, v k ∈ testFunctions Ω)
    (h : ∀ k l, ip (v k) (v l) = if k = l then 1 else 0) (θ : ℝ) :
    ∑ l, (θ - energy (v l)) ≤ seaEnergy d θ * volume.real Ω := by
  have h1 := (isBessel_of_orthonormal hv (orth_iff h)).trace_le hΩ.measurableSet hvol θ
  have h2 : ∀ l, mass (v l) = 1 := fun l => by rw [← ip_self', h, if_pos rfl, Complex.one_re]
  simpa only [h2, mul_one] using h1

end Forms

theorem eigenvalue_mono {Ω : Set (E d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    Monotone (dirichletEigenvalue Ω) := by
  intro k l h
  rw [ev_eq, ev_eq]
  exact (frm hd hΩ hne).mono h

/-- Only finitely many eigenvalues lie below a given number. -/
theorem eigenvalue_large {Ω : Set (E d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hvol : volume Ω ≠ ⊤)
    (lam : ℝ) : ∃ N : ℕ, ∀ k, N ≤ k → lam ≤ dirichletEigenvalue Ω k := by
  obtain ⟨N, hN⟩ := (frm hd hΩ hne).large (fun θ => seaEnergy d θ * volume.real Ω) (by
    intro θ n v hv
    simp only [AA_re]
    exact trace_orth hΩ hvol (v := fun k => (v k).1) (fun k => (v k).2) hv θ) lam
  refine ⟨N, fun k hk => ?_⟩
  rw [ev_eq]
  exact hN k hk

/-- The variational principle, upper bound for finite families. -/
theorem IsBessel.le_rieszMean {Ω : Set (E d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hvol : volume Ω ≠ ⊤) {ι : Type} [Fintype ι] {G : ι → E d → ℂ} (hG : IsBessel Ω G) (θ : ℝ) :
    ∑ l, (θ * mass (G l) - energy (G l)) ≤ rieszMean 1 Ω θ := by
  obtain ⟨n, hn⟩ := (frm hd hΩ hne).upper (fun l => (⟨G l, hG.mem l⟩ : testFunctions Ω)) (by
    intro h
    rw [BB_re]
    exact hG.bessel h ((tf.1 h.2).1.continuous.memLp_of_hasCompactSupport (tf.1 h.2).2.1)) θ
  obtain ⟨N, hN⟩ := eigenvalue_large hd hΩ hne hvol θ
  rw [riesz_eq (N := max n N) fun k hk => hN k ((le_max_right _ _).trans hk)]
  have h := hn (max n N) (le_max_left _ _)
  simp only [BB_re, AA_re] at h
  exact h

/-- The variational principle: one finite orthonormal family is nearly optimal for all `θ ≤ lam`. -/
theorem exists_nearly_optimal {Ω : Set (E d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hvol : volume Ω ≠ ⊤) (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (v : Fin N → E d → ℂ), (∀ k, v k ∈ testFunctions Ω) ∧
      (∀ k l, ip (v k) (v l) = Set.indicator {k} (fun _ => 1) l) ∧
      ∀ θ ≤ lam, rieszMean 1 Ω θ ≤ ∑ k, max (θ - energy (v k)) 0 + ε := by
  obtain ⟨N, hN⟩ := eigenvalue_large hd hΩ hne hvol lam
  obtain ⟨n, v, h1, h2⟩ := (frm hd hΩ hne).nearly N hε
  refine ⟨n, fun k => (v k).1, fun k => (v k).2,
    orth_iff (v := fun k => (v k).1) h1, fun θ hθ => ?_⟩
  rw [riesz_eq fun k hk => hθ.trans (hN k hk)]
  have h := h2 θ
  simp only [AA_re] at h
  exact h

/-- The inequality of Berezin, Li and Yau for `γ = 1`. -/
theorem rieszMean_one_le {Ω : Set (E d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hvol : volume Ω ≠ ⊤) (θ : ℝ) : rieszMean 1 Ω θ ≤ seaEnergy d θ * volume.real Ω := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, v, hv, h1, h2⟩ := exists_nearly_optimal hd hΩ hne hvol θ hε
  refine (h2 θ le_rfl).trans (add_le_add ?_ le_rfl)
  refine sum_max_le (fun k => θ - energy (v k)) _ fun s => ?_
  refine trace_orth hΩ hvol (v := fun k : s => v k) (fun k => hv k) (fun k l => ?_) θ
  rw [h1]
  by_cases hkl : k = l
  · subst hkl
    simp
  · have : (l : Fin N) ∉ ({(k : Fin N)} : Set (Fin N)) := fun h' =>
      hkl (Subtype.ext (mem_singleton_iff.1 h').symm)
    rw [Set.indicator_of_notMem this, if_neg hkl]

end OptimalBalls

end
