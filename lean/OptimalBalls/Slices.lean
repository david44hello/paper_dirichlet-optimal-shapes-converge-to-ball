-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Defs
public import OptimalBalls.EulerMac
public import OptimalBalls.IntervalForm
public import OptimalBalls.LayerCake

/-! # Sections in one direction: formula (3.4) of the paper -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace OptimalBalls

/-- The point with the coordinates `t, x'_0, x'_1, ...`. -/
def consE {n : ℕ} (t : ℝ) (x' : E n) : E (n + 1) := WithLp.toLp 2 (Fin.cons t (WithLp.ofLp x'))

/-! ### Basic properties of `consE`, `weylConst`, and `excess` -/

private lemma weylConst_nonneg (γ : ℝ) (d : ℕ) : 0 ≤ weylConst γ d :=
  integral_nonneg fun _ => Real.rpow_nonneg (le_max_right _ _) _

private def coordCLM {d : ℕ} (i : Fin d) : E d →L[ℝ] ℝ :=
  ({ toFun := fun x => x i
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : E d →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma coord_continuous {d : ℕ} (i : Fin d) : Continuous (fun x : E d => x i) :=
  (coordCLM i).continuous

private lemma piLp_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → E d) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma single_apply_eq {d : ℕ} (i j : Fin d) (a : ℝ) :
    EuclideanSpace.single i a j = if j = i then a else 0 := by
  simp

private lemma consE_zero {n : ℕ} (t : ℝ) (x' : E n) : consE t x' 0 = t := rfl

private lemma consE_succ {n : ℕ} (t : ℝ) (x' : E n) (i : Fin n) : consE t x' i.succ = x' i := by
  simp [consE]

private def consELinear (n : ℕ) : ℝ × E n →ₗ[ℝ] E (n + 1) where
  toFun p := consE p.1 p.2
  map_add' p q := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp [consE]
  map_smul' c p := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp [consE]

private def splitELinear (n : ℕ) : E (n + 1) →ₗ[ℝ] ℝ × E n where
  toFun x := (x 0, WithLp.toLp 2 (Fin.tail (WithLp.ofLp x)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_consE {n : ℕ} : Continuous (fun p : ℝ × E n => consE p.1 p.2) :=
  (consELinear n).continuous_of_finiteDimensional

private def consEHomeomorph (n : ℕ) : ℝ × E n ≃ₜ E (n + 1) where
  toFun p := consE p.1 p.2
  invFun x := (x 0, WithLp.toLp 2 (Fin.tail (WithLp.ofLp x)))
  left_inv := by
    rintro ⟨t, x'⟩
    ext
    · rfl
    · simp [consE]
  right_inv x := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp [consE]
  continuous_toFun := continuous_consE
  continuous_invFun := (splitELinear n).continuous_of_finiteDimensional

private lemma norm_consE_sq {n : ℕ} (t : ℝ) (x' : E n) :
    ‖consE t x'‖ ^ 2 = t ^ 2 + ‖x'‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [consE, Real.norm_eq_abs, sq_abs]

private lemma norm_consE_zero {n : ℕ} (x' : E n) : ‖consE 0 x'‖ = ‖x'‖ := by
  have hsq : ‖consE 0 x'‖ ^ 2 = ‖x'‖ ^ 2 := by
    rw [norm_consE_sq]
    ring
  nlinarith [norm_nonneg (consE 0 x'), norm_nonneg x']

private lemma abs_le_norm_consE {n : ℕ} (t : ℝ) (x' : E n) : |t| ≤ ‖consE t x'‖ := by
  have h1 : |t| ^ 2 ≤ ‖consE t x'‖ ^ 2 := by
    rw [sq_abs, norm_consE_sq]
    linarith [sq_nonneg ‖x'‖]
  nlinarith [abs_nonneg t, norm_nonneg (consE t x')]

private lemma norm_le_norm_consE {n : ℕ} (t : ℝ) (x' : E n) : ‖x'‖ ≤ ‖consE t x'‖ := by
  have h1 : ‖x'‖ ^ 2 ≤ ‖consE t x'‖ ^ 2 := by
    rw [norm_consE_sq]
    linarith [sq_nonneg t]
  nlinarith [norm_nonneg x', norm_nonneg (consE t x')]

private lemma consE_eq_add_smul_single {n : ℕ} (t : ℝ) (x' : E n) :
    consE t x' = consE 0 x' + t • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
  ext j
  refine Fin.cases ?_ ?_ j
  · simp [consE, single_apply_eq]
  · intro i
    simp [consE, single_apply_eq]

private lemma consE_zero_eq_sum_single {n : ℕ} (h : E n) :
    consE 0 h = ∑ i : Fin n, h i • EuclideanSpace.single i.succ (1 : ℝ) := by
  ext j
  rw [piLp_sum_apply]
  refine Fin.cases ?_ ?_ j
  · simp [consE, single_apply_eq]
  · intro k
    simp [consE, single_apply_eq]

private lemma measurePreserving_consE (n : ℕ) :
    MeasurePreserving (consEHomeomorph n).toMeasurableEquiv (volume.prod volume) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp1 : MeasurePreserving (Prod.map id (WithLp.ofLp : E n → (Fin n → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin n))
  have hmp2 : MeasurePreserving e.symm (volume.prod volume) volume := by
    have h : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    refine ⟨e.symm.measurable, ?_⟩
    rw [← h.map_eq, Measure.map_map e.symm.measurable e.measurable]
    simp [e]
  have hmp3 : MeasurePreserving (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → E (n + 1)) volume volume :=
    PiLp.volume_preserving_toLp _
  have hcomp := hmp3.comp (hmp2.comp hmp1)
  have hfun : ((WithLp.toLp 2 : (Fin (n + 1) → ℝ) → E (n + 1)) ∘
      (e.symm ∘ Prod.map id (WithLp.ofLp : E n → (Fin n → ℝ)))) =
      ⇑(consEHomeomorph n).toMeasurableEquiv := by
    funext ⟨t, x'⟩
    ext j
    change @Fin.insertNth n (fun _ => ℝ) 0 t (WithLp.ofLp x') j =
      @Fin.cons n (fun _ => ℝ) t (WithLp.ofLp x') j
    exact congrFun (Fin.insertNth_zero' t (WithLp.ofLp x')) j
  rwa [hfun] at hcomp

private lemma integral_consE {n : ℕ} {g : E (n + 1) → ℝ} (hg : Integrable g) :
    Integrable (fun x' : E n => ∫ t : ℝ, g (consE t x')) ∧
    ∫ x' : E n, ∫ t : ℝ, g (consE t x') = ∫ x : E (n + 1), g x := by
  have hmp := measurePreserving_consE n
  have hcomp : Integrable (fun p : ℝ × E n => g (consE p.1 p.2)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (consEHomeomorph n).toMeasurableEquiv.measurableEmbedding).mpr hg
  refine ⟨hcomp.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hcomp]
  exact hmp.integral_comp' g

private lemma finite_of_finrank_eq_succ {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
    (hdim : Module.finrank ℂ V = k + 1) : Module.Finite ℂ V :=
  Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℂ V)

private lemma nontrivial_of_finrank_eq_succ {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
    (hdim : Module.finrank ℂ V = k + 1) : Nontrivial V := by
  have : Module.Finite ℂ V := finite_of_finrank_eq_succ hdim
  exact (Module.finrank_pos_iff (R := ℂ)).mp (by omega)

private lemma dirichletEigenvalue_empty {d : ℕ} (k : ℕ) :
    dirichletEigenvalue (∅ : Set (E d)) k = 0 := by
  unfold dirichletEigenvalue
  have hempty : {m : ℝ | ∃ V : Submodule ℂ (E d → ℂ), V ≤ testFunctions (∅ : Set (E d)) ∧
      Module.finrank ℂ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u} = ∅ := by
    ext m
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨V, hV, hdim, -⟩
    have hnt : Nontrivial V := nontrivial_of_finrank_eq_succ hdim
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hts : tsupport v.1 ⊆ ∅ := (hV v.2).2.2
    apply hv
    ext x
    by_contra hne
    exact hts (subset_tsupport v.1 hne)
  rw [hempty, Real.sInf_empty]

private lemma excess_nonneg {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 1 ≤ γ) {Ω : Set (E d)}
    (hΩ : IsOpen Ω) (hvol : volume Ω ≠ ⊤) : 0 ≤ excess γ Ω := by
  by_cases hne : Ω.Nonempty
  · rw [(excess_eq hd hγ hΩ hne hvol).2]
    exact integral_nonneg fun θ => sub_nonneg.mpr (rieszMean_one_le hd hΩ hne hvol θ)
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    unfold excess
    simp only [rieszMean_eq_tsum]
    have h0 : ∀ k : ℕ, (max (1 - dirichletEigenvalue (∅ : Set (E d)) k) 0) ^ γ = 1 := by
      intro k
      rw [dirichletEigenvalue_empty]
      simp [Real.one_rpow]
    have hns : ¬ Summable (fun _ : ℕ => (1 : ℝ)) := by
      intro hs
      have h1 := tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds
      norm_num at h1
    simp [h0, tsum_eq_zero_of_not_summable hns, Measure.real]

/-! ### Positivity of mass, subspace extraction, and common compact support -/

private lemma mass_pos_of_ne_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E d → F} (hc : Continuous u) (hcs : HasCompactSupport u) (hne : u ≠ 0) :
    0 < mass u := by
  have hex : ∃ x₀, u x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨x₀, hx₀⟩ := hex
  set c : ℝ := ‖u x₀‖ ^ 2 / 2
  have hc_pos : 0 < c := by positivity
  have hopen : IsOpen {x : E d | c < ‖u x‖ ^ 2} :=
    isOpen_lt continuous_const (hc.norm.pow 2)
  have hmem : x₀ ∈ {x : E d | c < ‖u x‖ ^ 2} := by
    change c < ‖u x₀‖ ^ 2
    dsimp only [c]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hx₀)]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hmem
  have hint : Integrable (fun x => ‖u x‖ ^ 2) :=
    (hc.norm.pow 2).integrable_of_hasCompactSupport
      ((hcs.comp_left norm_zero).comp_left (zero_pow two_ne_zero))
  have hball_lt : volume (Metric.ball x₀ r) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall x₀ r).measure_lt_top
  have hvol_pos : 0 < volume.real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' hball_lt.ne
  have h1 : 0 < volume.real (Metric.ball x₀ r) * c := mul_pos hvol_pos hc_pos
  have h2 : volume.real (Metric.ball x₀ r) * c = ∫ _ in Metric.ball x₀ r, c := by
    rw [setIntegral_const, smul_eq_mul]
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hball_lt⟩
  have h3 : ∫ _ in Metric.ball x₀ r, c ≤ ∫ x in Metric.ball x₀ r, ‖u x‖ ^ 2 := by
    refine setIntegral_mono_on (integrable_const c) hint.integrableOn measurableSet_ball ?_
    intro x hx
    exact le_of_lt (hball hx)
  have h4 : ∫ x in Metric.ball x₀ r, ‖u x‖ ^ 2 ≤ ∫ x, ‖u x‖ ^ 2 :=
    setIntegral_le_integral hint (ae_of_all _ fun _ => sq_nonneg _)
  unfold mass
  linarith

private lemma exists_subspace_eigenvalue {d : ℕ} (hd : 1 ≤ d) {Ω : Set (E d)}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hvol : volume Ω ≠ ⊤) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Submodule ℂ (E d → ℂ), V ≤ testFunctions Ω ∧ Module.finrank ℂ V = k + 1 ∧
      ∀ u ∈ V, energy u ≤ (dirichletEigenvalue Ω k + ε) * mass u := by
  let S : ℕ → Set ℝ := fun j =>
    {m : ℝ | ∃ V : Submodule ℂ (E d → ℂ), V ≤ testFunctions Ω ∧ Module.finrank ℂ V = j + 1 ∧
      ∀ u ∈ V, energy u ≤ m * mass u}
  obtain ⟨N₀, hN₀⟩ := eigenvalue_large hd hΩ hne hvol 1
  set j := max k N₀
  have h1 : 1 ≤ sInf (S j) := hN₀ j (le_max_right _ _)
  have hSj_ne : (S j).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Real.sInf_empty] at h1
    linarith
  obtain ⟨m₀, V₀, hV₀, hdim₀, hbound₀⟩ := hSj_ne
  have hSk_ne : (S k).Nonempty := by
    refine ⟨m₀, ?_⟩
    have : Module.Finite ℂ V₀ := finite_of_finrank_eq_succ hdim₀
    let b : Module.Basis (Fin (j + 1)) ℂ V₀ := Module.finBasisOfFinrankEq ℂ V₀ hdim₀
    have hkj : k + 1 ≤ j + 1 := Nat.succ_le_succ (le_max_left _ _)
    let v : Fin (k + 1) → V₀ := fun i => b (Fin.castLE hkj i)
    let W₀ : Submodule ℂ V₀ := Submodule.span ℂ (Set.range v)
    let W : Submodule ℂ (E d → ℂ) := W₀.map V₀.subtype
    refine ⟨W, (Submodule.map_subtype_le V₀ W₀).trans hV₀, ?_, ?_⟩
    · have hli : LinearIndependent ℂ v := b.linearIndependent.comp _ (Fin.castLE_injective hkj)
      have hW₀ : Module.finrank ℂ W₀ = k + 1 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      rw [← (Submodule.equivMapOfInjective V₀.subtype Subtype.val_injective W₀).finrank_eq, hW₀]
    · intro u hu
      exact hbound₀ u (Submodule.map_subtype_le V₀ W₀ hu)
  have hlt : dirichletEigenvalue Ω k < dirichletEigenvalue Ω k + ε := lt_add_of_pos_right _ hε
  obtain ⟨m, ⟨V, hV, hdim, hbound⟩, hm⟩ := exists_lt_of_csInf_lt hSk_ne hlt
  refine ⟨V, hV, hdim, fun u hu => ?_⟩
  have hmass : 0 ≤ mass u := integral_nonneg fun _ => sq_nonneg _
  exact (hbound u hu).trans (mul_le_mul_of_nonneg_right hm.le hmass)

private lemma tsupport_finset_sum_subset {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → E d → ℂ) : tsupport (∑ i ∈ s, f i) ⊆ ⋃ i ∈ s, tsupport (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [tsupport]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (tsupport_add (f a) (∑ i ∈ s, f i)).trans ?_
    refine union_subset ?_ ?_
    · exact subset_iUnion_of_subset a (subset_iUnion_of_subset (Finset.mem_insert_self a s) Subset.rfl)
    · exact ih.trans (biUnion_subset_biUnion_left fun i hi => Finset.mem_insert_of_mem hi)

private lemma exists_compact_support_subspaces {d : ℕ} {Ω : Set (E d)} (N : ℕ)
    (V : Fin N → Submodule ℂ (E d → ℂ)) (hV : ∀ k, V k ≤ testFunctions Ω)
    (hdim : ∀ k, Module.finrank ℂ (V k) = k.1 + 1) :
    ∃ K : Set (E d), IsCompact K ∧ K ⊆ Ω ∧ ∀ k : Fin N, ∀ u ∈ V k, tsupport u ⊆ K := by
  have : ∀ k : Fin N, Module.Finite ℂ (V k) := fun k => finite_of_finrank_eq_succ (hdim k)
  let b : ∀ k : Fin N, Module.Basis (Fin (k.1 + 1)) ℂ (V k) :=
    fun k => Module.finBasisOfFinrankEq ℂ (V k) (hdim k)
  refine ⟨⋃ k : Fin N, ⋃ j : Fin (k.1 + 1), tsupport ((b k j : V k) : E d → ℂ), ?_, ?_, ?_⟩
  · exact isCompact_iUnion fun k => isCompact_iUnion fun j => (hV k (b k j).2).2.1
  · exact iUnion_subset fun k => iUnion_subset fun j => (hV k (b k j).2).2.2
  · intro k u hu
    have hrep : (⟨u, hu⟩ : V k) = ∑ j : Fin (k.1 + 1), (b k).repr ⟨u, hu⟩ j • b k j :=
      ((b k).sum_repr ⟨u, hu⟩).symm
    have hueq : u = ∑ j : Fin (k.1 + 1), (b k).repr ⟨u, hu⟩ j • ((b k j : V k) : E d → ℂ) := by
      have hsub := congrArg (V k).subtype hrep
      rw [map_sum] at hsub
      simp only [map_smul] at hsub
      exact hsub
    rw [hueq]
    refine (tsupport_finset_sum_subset Finset.univ _).trans ?_
    refine iUnion₂_subset fun j _ => ?_
    refine (tsupport_smul_subset_right (fun _ => (b k).repr ⟨u, hu⟩ j) ((b k j : V k) : E d → ℂ)).trans ?_
    exact subset_iUnion_of_subset k (subset_iUnion_of_subset j Subset.rfl)

/-! ### Maximal runs of a finite set of integers -/

private lemma exists_not_mem_add (S : Finset ℤ) (a : ℤ) : ∃ k : ℕ, a + (k : ℤ) ∉ S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · refine ⟨(max (S.max' hne - a + 1) 0).toNat, ?_⟩
    intro hmem
    have hle := S.le_max' _ hmem
    have hge : S.max' hne - a + 1 ≤ ((max (S.max' hne - a + 1) 0).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (le_max_right _ _)]
      exact le_max_left _ _
    omega

private lemma exists_not_mem_sub (S : Finset ℤ) (j : ℤ) : ∃ k : ℕ, j - (k : ℤ) - 1 ∉ S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · refine ⟨(max (j - S.min' hne) 0).toNat, ?_⟩
    intro hmem
    have hle := S.min'_le _ hmem
    have hge : j - S.min' hne ≤ ((max (j - S.min' hne) 0).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (le_max_right _ _)]
      exact le_max_left _ _
    omega

private def runLen (S : Finset ℤ) (a : ℤ) : ℕ := Nat.find (exists_not_mem_add S a)

private def runEnd (S : Finset ℤ) (a : ℤ) : ℤ := a + (runLen S a : ℤ)

private def runStarts (S : Finset ℤ) : Finset ℤ := S.filter (fun a => a - 1 ∉ S)

private lemma runLen_pos {S : Finset ℤ} {a : ℤ} (ha : a ∈ S) : 0 < runLen S a := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hspec := Nat.find_spec (exists_not_mem_add S a)
  change a + (runLen S a : ℤ) ∉ S at hspec
  rw [h0] at hspec
  simp only [Nat.cast_zero, add_zero] at hspec
  exact hspec ha

private lemma runEnd_not_mem (S : Finset ℤ) (a : ℤ) : runEnd S a ∉ S :=
  Nat.find_spec (exists_not_mem_add S a)

private lemma mem_of_mem_run {S : Finset ℤ} {a j : ℤ} (h1 : a ≤ j) (h2 : j < runEnd S a) :
    j ∈ S := by
  have hlt : (j - a).toNat < runLen S a := by
    have : ((j - a).toNat : ℤ) = j - a := Int.toNat_of_nonneg (by omega)
    unfold runEnd at h2
    omega
  by_contra hnot
  have heq : a + ((j - a).toNat : ℤ) = j := by
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  exact Nat.find_min (exists_not_mem_add S a) hlt (by rwa [heq])

private lemma exists_runStart_of_mem {S : Finset ℤ} {j : ℤ} (hj : j ∈ S) :
    ∃ a ∈ runStarts S, a ≤ j ∧ j < runEnd S a := by
  set k := Nat.find (exists_not_mem_sub S j)
  have hspec : j - (k : ℤ) - 1 ∉ S := Nat.find_spec (exists_not_mem_sub S j)
  have hmem_sub : ∀ m : ℕ, m ≤ k → j - (m : ℤ) ∈ S := by
    intro m hm
    rcases m with _ | m
    · simpa using hj
    · by_contra hnot
      have hmin := Nat.find_min (exists_not_mem_sub S j) (Nat.lt_of_succ_le hm)
      push Not at hmin
      have heq : j - (m : ℤ) - 1 = j - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      exact hnot (heq ▸ hmin)
  refine ⟨j - (k : ℤ), Finset.mem_filter.mpr ⟨hmem_sub k le_rfl, hspec⟩, by omega, ?_⟩
  by_contra hle
  push Not at hle
  have ha_le : j - (k : ℤ) ≤ runEnd S (j - (k : ℤ)) := by
    unfold runEnd; omega
  have hm_le : (j - runEnd S (j - (k : ℤ))).toNat ≤ k := by omega
  have heq : j - ((j - runEnd S (j - (k : ℤ))).toNat : ℤ) = runEnd S (j - (k : ℤ)) := by
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  exact runEnd_not_mem S (j - (k : ℤ)) (heq ▸ hmem_sub _ hm_le)

private lemma runEnd_le_of_lt {S : Finset ℤ} {a₁ a₂ : ℤ} (h₂ : a₂ ∈ runStarts S)
    (hlt : a₁ < a₂) : runEnd S a₁ ≤ a₂ := by
  by_contra hgt
  push Not at hgt
  exact (Finset.mem_filter.mp h₂).2 (mem_of_mem_run (a := a₁) (by omega) (by omega))

private lemma run_disjoint {S : Finset ℤ} {a₁ a₂ : ℤ} (h₁ : a₁ ∈ runStarts S)
    (h₂ : a₂ ∈ runStarts S) (hne : a₁ ≠ a₂) {h : ℝ} (hh : 0 < h) :
    Disjoint (Ioo (h * (a₁ : ℝ)) (h * (runEnd S a₁ : ℝ)))
      (Ioo (h * (a₂ : ℝ)) (h * (runEnd S a₂ : ℝ))) := by
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (runEnd S a₁ : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast runEnd_le_of_lt h₂ hlt
    have : h * (runEnd S a₁ : ℝ) ≤ h * (a₂ : ℝ) := mul_le_mul_of_nonneg_left hle hh.le
    linarith [ht₁.2, ht₂.1]
  · have hle : (runEnd S a₂ : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast runEnd_le_of_lt h₁ hgt
    have : h * (runEnd S a₂ : ℝ) ≤ h * (a₁ : ℝ) := mul_le_mul_of_nonneg_left hle hh.le
    linarith [ht₁.1, ht₂.2]

private lemma sum_runLen_eq_card (S : Finset ℤ) :
    ∑ a ∈ runStarts S, runLen S a = S.card := by
  have heq : S = (runStarts S).biUnion (fun a => Finset.Ico a (runEnd S a)) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · intro hj; exact exists_runStart_of_mem hj
    · rintro ⟨a, -, h1, h2⟩; exact mem_of_mem_run h1 h2
  have hdisj : (runStarts S : Set ℤ).PairwiseDisjoint (fun a => Finset.Ico a (runEnd S a)) := by
    intro a₁ h₁ a₂ h₂ hne
    change Disjoint (Finset.Ico a₁ (runEnd S a₁)) (Finset.Ico a₂ (runEnd S a₂))
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_Ico] at hj₁ hj₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := runEnd_le_of_lt h₂ hlt; omega
    · have := runEnd_le_of_lt h₁ hgt; omega
  conv_rhs => rw [heq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Int.card_Ico]
  unfold runEnd
  simp

private lemma exists_run_covering {S : Finset ℤ} {j₁ j₂ : ℤ} (hle : j₁ ≤ j₂)
    (hcov : ∀ j, j₁ ≤ j → j ≤ j₂ → j ∈ S) :
    ∃ a ∈ runStarts S, a ≤ j₁ ∧ j₂ + 1 ≤ runEnd S a := by
  obtain ⟨a, ha, h1, h2⟩ := exists_runStart_of_mem (hcov j₁ le_rfl hle)
  refine ⟨a, ha, h1, ?_⟩
  by_contra hlt
  push Not at hlt
  exact runEnd_not_mem S a (hcov (runEnd S a) (by omega) (by omega))

/-! ### Grid cubes and volumes -/

private def closedCube {d : ℕ} (h : ℝ) (z : Fin d → ℤ) : Set (E d) :=
  {x | ∀ i, h * (z i : ℝ) ≤ x i ∧ x i ≤ h * ((z i : ℝ) + 1)}

private def halfCube {d : ℕ} (h : ℝ) (z : Fin d → ℤ) : Set (E d) :=
  {x | ∀ i, h * (z i : ℝ) ≤ x i ∧ x i < h * ((z i : ℝ) + 1)}

private def cellIdx {d : ℕ} (h : ℝ) (x : E d) : Fin d → ℤ :=
  fun i => ⌊x i / h⌋

private lemma mem_halfCube_iff {d : ℕ} {h : ℝ} (hh : 0 < h) (z : Fin d → ℤ) (x : E d) :
    x ∈ halfCube h z ↔ cellIdx h x = z := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  simp only [cellIdx, Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh, mul_comm _ h]

private lemma halfCube_subset_closedCube {d : ℕ} (h : ℝ) (z : Fin d → ℤ) :
    halfCube h z ⊆ closedCube h z := fun _ hx i => ⟨(hx i).1, (hx i).2.le⟩

private lemma measurableSet_halfCube {d : ℕ} (h : ℝ) (z : Fin d → ℤ) :
    MeasurableSet (halfCube h z) := by
  have heq : halfCube h z = ⋂ i : Fin d, (fun x : E d => x i) ⁻¹' Ico (h * (z i : ℝ)) (h * ((z i : ℝ) + 1)) := by
    ext x; simp [halfCube, Ico]
  rw [heq]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (coord_continuous i).measurable

private lemma dist_le_of_mem_closedCube {d : ℕ} {h : ℝ} (hh : 0 < h) {z : Fin d → ℤ}
    {x y : E d} (hx : x ∈ closedCube h z) (hy : y ∈ closedCube h z) :
    dist x y ≤ Real.sqrt d * h := by
  have hsq : dist x y ^ 2 ≤ (Real.sqrt d * h) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ h ^ 2 := by
      intro i
      have hxi := hx i
      have hyi := hy i
      have habs : |x i - y i| ≤ h := by
        rw [abs_le]
        constructor <;> linarith
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [abs_nonneg (x i - y i), sq_abs (x i - y i)]
    calc ∑ i : Fin d, ‖(x - y) i‖ ^ 2
        ≤ ∑ _i : Fin d, h ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (d : ℝ) * h ^ 2 := by simp
      _ = (Real.sqrt d * h) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  nlinarith [dist_nonneg (x := x) (y := y), mul_nonneg (Real.sqrt_nonneg d) hh.le]

private lemma finite_closedCube_subset {d : ℕ} {h : ℝ} (hh : 0 < h) {Ω : Set (E d)}
    (hbdd : Bornology.IsBounded Ω) : {z : Fin d → ℤ | closedCube h z ⊆ Ω}.Finite := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E d)
  set M : ℤ := ⌈max R 0 / h⌉
  have hsub : {z : Fin d → ℤ | closedCube h z ⊆ Ω} ⊆ Set.univ.pi (fun _ : Fin d => Icc (-M) M) := by
    intro z hz i _
    let x : E d := WithLp.toLp 2 (fun j => h * (z j : ℝ))
    have hx_cube : x ∈ closedCube h z := by
      intro j
      change h * (z j : ℝ) ≤ h * (z j : ℝ) ∧ h * (z j : ℝ) ≤ h * ((z j : ℝ) + 1)
      exact ⟨le_rfl, by linarith⟩
    have hx_ball : x ∈ Metric.closedBall (0 : E d) R := hR (hz hx_cube)
    rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
    have hi_le : ‖x i‖ ≤ ‖x‖ := by
      have hsq : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
      nlinarith [norm_nonneg (x i), norm_nonneg x]
    have habs : |h * (z i : ℝ)| ≤ max R 0 := by
      have : |h * (z i : ℝ)| = ‖x i‖ := by simp [x, Real.norm_eq_abs]
      rw [this]
      exact hi_le.trans (hx_ball.trans (le_max_left R 0))
    rw [abs_mul, abs_of_pos hh] at habs
    have hdiv : |(z i : ℝ)| ≤ max R 0 / h := (le_div_iff₀ hh).mpr (by linarith)
    have hM : max R 0 / h ≤ (M : ℝ) := Int.le_ceil _
    have hzi : |(z i : ℝ)| ≤ (M : ℝ) := hdiv.trans hM
    rw [abs_le] at hzi
    exact ⟨by exact_mod_cast hzi.1, by exact_mod_cast hzi.2⟩
  exact (Set.Finite.pi fun _ => Set.finite_Icc (-M) M).subset hsub

private lemma volume_halfCube {d : ℕ} {h : ℝ} (hh : 0 < h) (z : Fin d → ℤ) :
    volume (halfCube h z) = ENNReal.ofReal (h ^ d) := by
  let B : Set (Fin d → ℝ) := Set.univ.pi fun i => Ico (h * (z i : ℝ)) (h * ((z i : ℝ) + 1))
  have hpre : halfCube h z = (WithLp.ofLp : E d → (Fin d → ℝ)) ⁻¹' B := by
    ext x
    simp [halfCube, B, Set.mem_pi]
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hmp : MeasurePreserving (WithLp.ofLp : E d → (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp _
  rw [hpre, ← Measure.map_apply hmp.measurable hB_meas, hmp.map_eq]
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) B = ENNReal.ofReal (h ^ d)
  rw [Measure.pi_pi]
  have hterm : ∀ i : Fin d, volume (Ico (h * (z i : ℝ)) (h * ((z i : ℝ) + 1))) = ENNReal.ofReal h := by
    intro i
    rw [Real.volume_Ico]
    congr 1
    ring
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hh.le]

private lemma volume_real_halfCube {d : ℕ} {h : ℝ} (hh : 0 < h) (z : Fin d → ℤ) :
    volume.real (halfCube h z) = h ^ d := by
  rw [Measure.real, volume_halfCube hh z, ENNReal.toReal_ofReal (pow_nonneg hh.le d)]

private lemma pairwiseDisjoint_halfCube {d : ℕ} {h : ℝ} (hh : 0 < h) :
    Pairwise (Function.onFun Disjoint (halfCube (d := d) h)) := by
  intro z₁ z₂ hne
  change Disjoint (halfCube h z₁) (halfCube h z₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_halfCube_iff hh] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

private lemma card_mul_pow_le_volume {d : ℕ} {h : ℝ} (hh : 0 < h) {Ω : Set (E d)}
    (hvol : volume Ω ≠ ⊤) (Z : Finset (Fin d → ℤ)) (hZ : ∀ z ∈ Z, closedCube h z ⊆ Ω) :
    (Z.card : ℝ) * h ^ d ≤ volume.real Ω := by
  have hsub : (⋃ z ∈ Z, halfCube h z) ⊆ Ω :=
    iUnion₂_subset fun z hz => (halfCube_subset_closedCube h z).trans (hZ z hz)
  have hdisj : (Z : Set (Fin d → ℤ)).PairwiseDisjoint (halfCube h) :=
    fun z₁ _ z₂ _ hne => pairwiseDisjoint_halfCube hh hne
  have hmeas : volume (⋃ z ∈ Z, halfCube h z) = ∑ z ∈ Z, volume (halfCube h z) :=
    measure_biUnion_finset hdisj fun z _ => measurableSet_halfCube h z
  have hle : ∑ z ∈ Z, volume (halfCube h z) ≤ volume Ω := hmeas ▸ measure_mono hsub
  have hsum : ∑ z ∈ Z, volume (halfCube h z) = ENNReal.ofReal ((Z.card : ℝ) * h ^ d) := by
    simp only [volume_halfCube hh, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hsum] at hle
  have hreal := ENNReal.toReal_mono hvol hle
  rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh.le _))] at hreal

private lemma exists_isCompact_subset_of_isOpen {n : ℕ} {T : Set (E n)} (hT : IsOpen T)
    (hvol : volume T ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ T' : Set (E n), IsCompact T' ∧ T' ⊆ T ∧ volume.real T - ε ≤ volume.real T' := by
  obtain ⟨K, hKT, hK, hdiff⟩ :=
    hT.measurableSet.exists_isCompact_sdiff_lt hvol (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨K, hK, hKT, ?_⟩
  have hle : volume T ≤ volume K + volume (T \ K) := by
    calc volume T ≤ volume (K ∪ (T \ K)) := measure_mono fun x hx => by
          by_cases hxK : x ∈ K
          · exact Or.inl hxK
          · exact Or.inr ⟨hx, hxK⟩
      _ ≤ volume K + volume (T \ K) := measure_union_le _ _
  have hK_ne : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hdiff_ne : volume (T \ K) ≠ ⊤ := (hdiff.trans ENNReal.ofReal_lt_top).ne
  have hreal : volume.real T ≤ volume.real K + volume.real (T \ K) := by
    simpa [Measure.real, ENNReal.toReal_add hK_ne hdiff_ne] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hK_ne, hdiff_ne⟩) hle
  have hdiff_real : volume.real (T \ K) ≤ ε := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff.le
    rwa [ENNReal.toReal_ofReal hε.le] at this
  linarith

/-! ### Hilbert space `H1 = L²(ℝ; ℂ)`, sine basis vectors, and slice map -/

private abbrev H1 : Type := Lp ℂ 2 (volume : Measure ℝ)

private lemma separable_H1 : TopologicalSpace.SeparableSpace H1 := by
  have h2 : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have hsc : SecondCountableTopology H1 := Lp.SecondCountableTopology
  infer_instance

private lemma nontrivial_H1 : Nontrivial H1 := by
  refine ⟨indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (by simp) (1 : ℂ), 0, fun h => ?_⟩
  have h1 := congrArg norm h
  rw [norm_indicatorConstLp (by simp) (by simp)] at h1
  simp at h1

private lemma memLp_indicator_const_real {s : Set ℝ} (hs : MeasurableSet s) (hfin : volume s < ⊤)
    (c : ℝ) : MemLp (s.indicator (fun _ : ℝ => c)) 2 (volume : Measure ℝ) := by
  have hsm : AEStronglyMeasurable (s.indicator (fun _ : ℝ => c)) volume :=
    aestronglyMeasurable_const.indicator hs
  refine (memLp_two_iff_integrable_sq hsm).mpr ?_
  have heq : (fun t : ℝ => s.indicator (fun _ : ℝ => c) t ^ 2) = s.indicator (fun _ : ℝ => c ^ 2) := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht]
  rw [heq, integrable_indicator_iff hs]
  have : IsFiniteMeasure (volume.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  exact integrable_const (c ^ 2)

private lemma memLp_sineFun (a l : ℝ) (k : ℕ) :
    MemLp (fun t : ℝ => (sineFun a l k t : ℂ)) 2 (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (sineFun a l k t : ℂ)) volume := by
    have hcont : Continuous (fun t : ℝ => ((Real.sqrt (2 / l) * Real.sin (Real.pi * (k + 1) * (t - a) / l) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_sin.comp
          (((continuous_const.mul (continuous_id.sub continuous_const)).div_const l))))
    have heq : (fun t : ℝ => (sineFun a l k t : ℂ)) =
        (Ioo a (a + l)).indicator (fun t : ℝ => ((Real.sqrt (2 / l) * Real.sin (Real.pi * (k + 1) * (t - a) / l) : ℝ) : ℂ)) := by
      ext t
      by_cases ht : t ∈ Ioo a (a + l) <;> simp [sineFun, ht]
    rw [heq]
    exact hcont.aestronglyMeasurable.indicator measurableSet_Ioo
  have hdom : MemLp ((Ioo a (a + l)).indicator (fun _ : ℝ => Real.sqrt (2 / l))) 2 (volume : Measure ℝ) :=
    memLp_indicator_const_real measurableSet_Ioo measure_Ioo_lt_top (Real.sqrt (2 / l))
  refine hdom.mono hmeas (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Ioo a (a + l)
  · simp only [sineFun, Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (2 / l) * |Real.sin (Real.pi * (↑k + 1) * (t - a) / l)|
        ≤ Real.sqrt (2 / l) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 / l) := mul_one _
  · simp [sineFun, ht]

private def sineLp (a l : ℝ) (k : ℕ) : H1 :=
  (memLp_sineFun a l k).toLp (fun t => (sineFun a l k t : ℂ))

private lemma inner_toLp_real {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ t, starRingEnd ℂ (f t) * g t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t ht₁ ht₂
  rw [ht₁, ht₂, RCLike.inner_apply]
  ring

private lemma norm_sq_eq_integral_of_ae {F : H1} {g : ℝ → ℂ}
    (hFg : (F : ℝ → ℂ) =ᵐ[volume] g) :
    ‖F‖ ^ 2 = ∫ t : ℝ, ‖g t‖ ^ 2 := by
  have h1 : inner ℂ F F = (((‖F‖ ^ 2 : ℝ) : ℂ)) := by
    simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) F
  have h2 : inner ℂ F F = (((∫ t : ℝ, ‖g t‖ ^ 2 : ℝ) : ℂ)) := by
    rw [L2.inner_def]
    have hcongr : ∫ t : ℝ, inner ℂ (F t) (F t) = ∫ t : ℝ, (((‖g t‖ ^ 2 : ℝ) : ℂ)) := by
      refine integral_congr_ae ?_
      filter_upwards [hFg] with t ht
      rw [ht]
      simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (g t)
    rw [hcongr]
    exact integral_ofReal
  exact_mod_cast h1.symm.trans h2

private lemma norm_toLp_sq_real {f : ℝ → ℂ} (hf : MemLp f 2) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 :=
  norm_sq_eq_integral_of_ae hf.coeFn_toLp

private lemma inner_sineLp_same {a l : ℝ} (hl : 0 < l) (k₁ k₂ : ℕ) :
    inner ℂ (sineLp a l k₁) (sineLp a l k₂) = if k₁ = k₂ then 1 else 0 := by
  unfold sineLp
  rw [inner_toLp_real]
  have hpt : ∀ t : ℝ, starRingEnd ℂ (sineFun a l k₁ t : ℂ) * (sineFun a l k₂ t : ℂ) =
      (((sineFun a l k₁ t * sineFun a l k₂ t : ℝ) : ℂ)) := fun t => by
    simp [Complex.conj_ofReal]
  simp_rw [hpt]
  have hof : ∫ t : ℝ, (((sineFun a l k₁ t * sineFun a l k₂ t : ℝ) : ℂ)) =
      (((∫ t : ℝ, sineFun a l k₁ t * sineFun a l k₂ t : ℝ) : ℂ)) := integral_ofReal
  rw [hof, sineFun_orthonormal hl k₁ k₂]
  split_ifs <;> simp

private lemma inner_sineLp_disjoint {a₁ l₁ a₂ l₂ : ℝ}
    (hdisj : Disjoint (Ioo a₁ (a₁ + l₁)) (Ioo a₂ (a₂ + l₂))) (k₁ k₂ : ℕ) :
    inner ℂ (sineLp a₁ l₁ k₁) (sineLp a₂ l₂ k₂) = 0 := by
  unfold sineLp
  rw [inner_toLp_real]
  have hzero : ∀ t : ℝ, starRingEnd ℂ (sineFun a₁ l₁ k₁ t : ℂ) * (sineFun a₂ l₂ k₂ t : ℂ) = 0 := by
    intro t
    by_cases ht₁ : t ∈ Ioo a₁ (a₁ + l₁)
    · have ht₂ : t ∉ Ioo a₂ (a₂ + l₂) := Set.disjoint_left.mp hdisj ht₁
      simp [sineFun, ht₂]
    · simp [sineFun, ht₁]
  simp_rw [hzero]
  simp

private lemma slice_memLp {n : ℕ} {u : E (n + 1) → ℂ} (hc : Continuous u)
    (hcs : HasCompactSupport u) (x' : E n) :
    MemLp (fun t : ℝ => u (consE t x')) 2 (volume : Measure ℝ) := by
  have hcont : Continuous (fun t : ℝ => u (consE t x')) :=
    hc.comp (continuous_consE.comp (continuous_id.prodMk continuous_const))
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : E (n + 1))
  have hsupp : Function.support (fun t : ℝ => u (consE t x')) ⊆ Icc (-max R 0) (max R 0) := by
    intro t ht
    have hmem : consE t x' ∈ Metric.closedBall (0 : E (n + 1)) R :=
      hR (subset_tsupport u ht)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have habs : |t| ≤ max R 0 := (abs_le_norm_consE t x').trans (hmem.trans (le_max_left R 0))
    exact abs_le.mp habs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -max R 0) (b := max R 0)).exists_bound_of_continuousOn hcont.continuousOn
  have hdom : MemLp ((Icc (-max R 0) (max R 0)).indicator (fun _ : ℝ => max C 0)) 2 (volume : Measure ℝ) :=
    memLp_indicator_const_real measurableSet_Icc measure_Icc_lt_top (max C 0)
  refine hdom.mono hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Icc (-max R 0) (max R 0)
  · simp only [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0)]
    exact (hC t ht).trans (le_max_left C 0)
  · have hu0 : u (consE t x') = 0 := by
      by_contra hne
      exact ht (hsupp hne)
    simp [hu0, ht]

private def sliceLp {n : ℕ} (u : E (n + 1) → ℂ) (x' : E n) : H1 :=
  @dite _ (MemLp (fun t : ℝ => u (consE t x')) 2 (volume : Measure ℝ))
    (Classical.propDecidable _) (fun h => h.toLp (fun t => u (consE t x'))) (fun _ => 0)

private lemma sliceLp_eq_toLp {n : ℕ} {u : E (n + 1) → ℂ} (hc : Continuous u)
    (hcs : HasCompactSupport u) (x' : E n) :
    sliceLp u x' = (slice_memLp hc hcs x').toLp (fun t => u (consE t x')) := by
  unfold sliceLp
  exact dite_eq_left (slice_memLp hc hcs x')

private lemma sliceLp_add {n : ℕ} {u v : E (n + 1) → ℂ}
    (hu : u ∈ testFunctions (univ : Set (E (n + 1))))
    (hv : v ∈ testFunctions (univ : Set (E (n + 1)))) :
    sliceLp (u + v) = sliceLp u + sliceLp v := by
  ext1 x'
  have huv : u + v ∈ testFunctions (univ : Set (E (n + 1))) := (testFunctions univ).add_mem hu hv
  rw [Pi.add_apply, sliceLp_eq_toLp huv.1.continuous huv.2.1,
    sliceLp_eq_toLp hu.1.continuous hu.2.1, sliceLp_eq_toLp hv.1.continuous hv.2.1]
  exact MemLp.toLp_add (slice_memLp hu.1.continuous hu.2.1 x') (slice_memLp hv.1.continuous hv.2.1 x')

private lemma sliceLp_smul {n : ℕ} (c : ℂ) {u : E (n + 1) → ℂ}
    (hu : u ∈ testFunctions (univ : Set (E (n + 1)))) :
    sliceLp (c • u) = c • sliceLp u := by
  ext1 x'
  have hcu : c • u ∈ testFunctions (univ : Set (E (n + 1))) := (testFunctions univ).smul_mem c hu
  rw [Pi.smul_apply, sliceLp_eq_toLp hcu.1.continuous hcu.2.1,
    sliceLp_eq_toLp hu.1.continuous hu.2.1]
  exact MemLp.toLp_const_smul c (slice_memLp hu.1.continuous hu.2.1 x')

private lemma hasCompactSupport_sliceLp {n : ℕ} {u : E (n + 1) → ℂ}
    (hc : Continuous u) (hcs : HasCompactSupport u) :
    HasCompactSupport (sliceLp u) := by
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : E (n + 1))
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) R) ?_
  intro x' hx'
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have hzero : (fun t : ℝ => u (consE t x')) = 0 := by
    ext t
    by_contra hne
    have hmem := hR (subset_tsupport u hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [norm_le_norm_consE t x']
  have hnorm_sq : ‖sliceLp u x'‖ ^ 2 = 0 := by
    have h0 : ∀ t : ℝ, u (consE t x') = 0 := fun t => congrFun hzero t
    rw [sliceLp_eq_toLp hc hcs, norm_toLp_sq_real]
    simp [h0]
  have hnorm : ‖sliceLp u x'‖ = 0 := by nlinarith [norm_nonneg (sliceLp u x')]
  exact hx' (norm_eq_zero.mp hnorm)

private lemma pd_mem_testFunctions_univ {d : ℕ} {u : E d → ℂ}
    (hu : u ∈ testFunctions (univ : Set (E d))) (i : Fin d) :
    pd i u ∈ testFunctions (univ : Set (E d)) ∧ tsupport (pd i u) ⊆ tsupport u := by
  have hcd : ContDiff ℝ ∞ (pd i u) :=
    (hu.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hsupp : Function.support (pd i u) ⊆ tsupport u := by
    intro x hx
    by_contra hnot
    have hev : u =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with y hy
      by_contra hne
      exact hy (subset_tsupport u hne)
    have hfd : fderiv ℝ u x = 0 := by
      rw [hev.fderiv_eq]
      simp
    apply hx
    simp [pd, hfd]
  have hts : tsupport (pd i u) ⊆ tsupport u := closure_minimal hsupp (isClosed_tsupport u)
  exact ⟨⟨hcd, HasCompactSupport.of_support_subset_isCompact hu.2.1 hsupp, subset_univ _⟩, hts⟩

private lemma clm_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    (T : ι → E →L[ℝ] F) (v : E) :
    (∑ i ∈ s, T i) v = ∑ i ∈ s, T i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private def smulRightCLM {n : ℕ} (c : E n →L[ℝ] ℝ) : H1 →L[ℝ] (E n →L[ℝ] H1) :=
  LinearMap.mkContinuous
    { toFun := fun y => c.smulRight y
      map_add' := fun y₁ y₂ => by ext v; simp [smul_add]
      map_smul' := fun r y => ContinuousLinearMap.ext fun v => smul_comm (c v) r y }
    ‖c‖
    (fun y => by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg c) (norm_nonneg y)) fun v => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖c v‖ * ‖y‖ ≤ (‖c‖ * ‖v‖) * ‖y‖ := mul_le_mul_of_nonneg_right (c.le_opNorm v) (norm_nonneg y)
        _ = ‖c‖ * ‖y‖ * ‖v‖ := by ring)

private lemma contDiff_finset_sum_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι) {k : WithTop ℕ∞}
    {f : ι → E → F} (hf : ∀ i ∈ s, ContDiff ℝ k (f i)) :
    ContDiff ℝ k (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (0 : F)))
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma coeFn_finset_sum_H1 {ι : Type*} (s : Finset ι) (f : ι → H1) :
    ((∑ i ∈ s, f i : H1) : ℝ → ℂ) =ᵐ[volume] fun t => ∑ i ∈ s, ((f i : H1) : ℝ → ℂ) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 volume
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with t ht1 ht2
    rw [ht1, Pi.add_apply, ht2]

private lemma hasFDerivAt_sliceLp {n : ℕ} {u : E (n + 1) → ℂ}
    (hu : u ∈ testFunctions (univ : Set (E (n + 1)))) (x' : E n) :
    HasFDerivAt (sliceLp u) (∑ i : Fin n, (coordCLM i).smulRight (sliceLp (pd i.succ u) x')) x' := by
  let L : E n →L[ℝ] H1 := ∑ i : Fin n, (coordCLM i).smulRight (sliceLp (pd i.succ u) x')
  have hpd_mem : ∀ j : Fin (n + 1), pd j u ∈ testFunctions (univ : Set (E (n + 1))) :=
    fun j => (pd_mem_testFunctions_univ hu j).1
  have hpd_tsupp : ∀ j : Fin (n + 1), tsupport (pd j u) ⊆ tsupport u :=
    fun j => (pd_mem_testFunctions_univ hu j).2
  obtain ⟨R₀, hR₀⟩ := hu.2.1.isBounded.subset_closedBall (0 : E (n + 1))
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hR : tsupport u ⊆ Metric.closedBall (0 : E (n + 1)) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  have hexM : ∀ i : Fin n, ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ y : E (n + 1), ‖fderiv ℝ (pd i.succ u) y‖ ≤ Mi := by
    intro i
    have hcont_fd : Continuous (fderiv ℝ (pd i.succ u)) :=
      (hpd_mem i.succ).1.continuous_fderiv (by simp)
    obtain ⟨Ci, hCi⟩ := hu.2.1.exists_bound_of_continuousOn hcont_fd.continuousOn
    refine ⟨max Ci 0, le_max_right Ci 0, fun y => ?_⟩
    by_cases hy : y ∈ tsupport u
    · exact (hCi y hy).trans (le_max_left Ci 0)
    · have hny : y ∉ tsupport (pd i.succ u) := fun hmem => hy (hpd_tsupp i.succ hmem)
      have hev : pd i.succ u =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport (pd i.succ u)).isOpen_compl.mem_nhds hny] with w hw
        by_contra hne
        exact hw (subset_tsupport (pd i.succ u) hne)
      have hfd0 : fderiv ℝ (pd i.succ u) y = 0 := by rw [hev.fderiv_eq]; simp
      rw [hfd0, norm_zero]
      exact le_max_right Ci 0
  choose Mi hMi_nn hMi_bound using hexM
  set M : ℝ := ∑ i : Fin n, Mi i
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ => hMi_nn i
  set C : ℝ := Real.sqrt (2 * R) * M
  have hC_nn : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hM_nn
  have hquad : ∀ h : E n, ‖sliceLp u (x' + h) - sliceLp u x' - L h‖ ≤ C * ‖h‖ ^ 2 := by
    intro h
    let rem : ℝ → ℂ := fun t =>
      u (consE t (x' + h)) - u (consE t x') - ∑ i : Fin n, h i • pd i.succ u (consE t x')
    have hLh : L h = ∑ i : Fin n, h i • sliceLp (pd i.succ u) x' := by
      dsimp only [L]
      rw [clm_sum_apply]
      exact Finset.sum_congr rfl fun i _ => rfl
    have hrem_ae : ((sliceLp u (x' + h) - sliceLp u x' - L h : H1) : ℝ → ℂ) =ᵐ[volume] rem := by
      have h1 : ((sliceLp u (x' + h) : H1) : ℝ → ℂ) =ᵐ[volume] fun t => u (consE t (x' + h)) := by
        rw [sliceLp_eq_toLp hu.1.continuous hu.2.1]
        exact (slice_memLp hu.1.continuous hu.2.1 (x' + h)).coeFn_toLp
      have h2 : ((sliceLp u x' : H1) : ℝ → ℂ) =ᵐ[volume] fun t => u (consE t x') := by
        rw [sliceLp_eq_toLp hu.1.continuous hu.2.1]
        exact (slice_memLp hu.1.continuous hu.2.1 x').coeFn_toLp
      have h3_each : ∀ i : Fin n,
          ((h i • sliceLp (pd i.succ u) x' : H1) : ℝ → ℂ) =ᵐ[volume]
            fun t => h i • pd i.succ u (consE t x') := by
        intro i
        have hpi := hpd_mem i.succ
        filter_upwards [Lp.coeFn_smul (h i) (sliceLp (pd i.succ u) x'),
          (slice_memLp hpi.1.continuous hpi.2.1 x').coeFn_toLp] with t ht1 ht2
        rw [ht1, Pi.smul_apply, sliceLp_eq_toLp hpi.1.continuous hpi.2.1, ht2]
      have h3_all : ∀ᵐ t ∂(volume : Measure ℝ), ∀ i : Fin n,
          ((h i • sliceLp (pd i.succ u) x' : H1) : ℝ → ℂ) t = h i • pd i.succ u (consE t x') :=
        ae_all_iff.mpr h3_each
      rw [hLh]
      filter_upwards
        [Lp.coeFn_sub (sliceLp u (x' + h) - sliceLp u x') (∑ i : Fin n, h i • sliceLp (pd i.succ u) x'),
         Lp.coeFn_sub (sliceLp u (x' + h)) (sliceLp u x'),
         coeFn_finset_sum_H1 Finset.univ (fun i : Fin n => h i • sliceLp (pd i.succ u) x'),
         h1, h2, h3_all] with t hsub1 hsub2 hsum ht1 ht2 ht3
      rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, ht1, ht2, hsum]
      simp only [rem]
      congr 1
      exact Finset.sum_congr rfl fun i _ => ht3 i
    have hrem_pt : ∀ t : ℝ, ‖rem t‖ ≤ M * ‖h‖ ^ 2 := by
      intro t
      have hpd_diff : ∀ i : Fin n, ∀ s ∈ Icc (0 : ℝ) 1,
          ‖pd i.succ u (consE t (x' + s • h)) - pd i.succ u (consE t x')‖ ≤ Mi i * ‖h‖ := by
        intro i s hs
        let ψ : ℝ → ℂ := fun τ => pd i.succ u (consE t (x' + (τ * s) • h))
        let ψ' : ℝ → ℂ := fun τ => fderiv ℝ (pd i.succ u) (consE t (x' + (τ * s) • h)) (s • consE 0 h)
        have hline_ψ : (fun τ : ℝ => consE t (x' + (τ * s) • h)) =
            fun τ : ℝ => consE t x' + τ • (s • consE 0 h) := by
          ext τ j
          refine Fin.cases ?_ ?_ j
          · simp [consE]
          · intro k; simp [consE]; ring
        have hderiv_ψ : ∀ τ : ℝ, HasDerivAt ψ (ψ' τ) τ := fun τ => by
          have h1 : HasDerivAt (fun r : ℝ => consE t (x' + (r * s) • h)) (s • consE 0 h) τ := by
            rw [hline_ψ]
            simpa using ((hasDerivAt_id τ).smul_const (s • consE 0 h)).const_add (consE t x')
          exact ((hpd_mem i.succ).1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ h1
        have hψ'_cont : Continuous ψ' :=
          (((hpd_mem i.succ).1.continuous_fderiv (by simp)).comp
            (continuous_consE.comp (continuous_const.prodMk
              (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))))).clm_apply
            continuous_const
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ _ => hderiv_ψ τ) (hψ'_cont.intervalIntegrable 0 1)
        have hdiff_eq : pd i.succ u (consE t (x' + s • h)) - pd i.succ u (consE t x') = ψ 1 - ψ 0 := by
          simp [ψ]
        rw [hdiff_eq, ← hftc]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mi i * ‖h‖)
          (a := (0 : ℝ)) (b := 1) (f := ψ') (fun τ _ => by
            calc ‖ψ' τ‖ ≤ ‖fderiv ℝ (pd i.succ u) (consE t (x' + (τ * s) • h))‖ * ‖s • consE 0 h‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ Mi i * (‖s‖ * ‖consE 0 h‖) := by
                  rw [norm_smul]
                  exact mul_le_mul_of_nonneg_right (hMi_bound i _) (by positivity)
              _ = Mi i * (|s| * ‖h‖) := by rw [Real.norm_eq_abs, norm_consE_zero]
              _ ≤ Mi i * (1 * ‖h‖) := by
                  refine mul_le_mul_of_nonneg_left ?_ (hMi_nn i)
                  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
                  rw [abs_of_nonneg hs.1]; exact hs.2
              _ = Mi i * ‖h‖ := by ring)
        simpa using hle
      let φ : ℝ → ℂ := fun s =>
        u (consE t (x' + s • h)) - s • ∑ i : Fin n, h i • pd i.succ u (consE t x')
      let φ' : ℝ → ℂ := fun s =>
        ∑ i : Fin n, h i • (pd i.succ u (consE t (x' + s • h)) - pd i.succ u (consE t x'))
      have hline : (fun s : ℝ => consE t (x' + s • h)) = fun s : ℝ => consE t x' + s • consE 0 h := by
        ext s j
        refine Fin.cases ?_ ?_ j <;> simp [consE]
      have hderiv_φ : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s => by
        have h1 : HasDerivAt (fun r : ℝ => consE t (x' + r • h)) (consE 0 h) s := by
          rw [hline]
          simpa using ((hasDerivAt_id s).smul_const (consE 0 h)).const_add (consE t x')
        have h2 : HasDerivAt (fun r : ℝ => u (consE t (x' + r • h)))
            (fderiv ℝ u (consE t (x' + s • h)) (consE 0 h)) s :=
          (hu.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1
        have hfd_eq : fderiv ℝ u (consE t (x' + s • h)) (consE 0 h) =
            ∑ i : Fin n, h i • pd i.succ u (consE t (x' + s • h)) := by
          rw [consE_zero_eq_sum_single h, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          rfl
        rw [hfd_eq] at h2
        have h3 : HasDerivAt (fun r : ℝ => r • ∑ i : Fin n, h i • pd i.succ u (consE t x'))
            (∑ i : Fin n, h i • pd i.succ u (consE t x')) s := by
          simpa using (hasDerivAt_id s).smul_const (∑ i : Fin n, h i • pd i.succ u (consE t x'))
        have hsub := h2.sub h3
        have hφ'_eq : (∑ i : Fin n, h i • pd i.succ u (consE t (x' + s • h))) -
            (∑ i : Fin n, h i • pd i.succ u (consE t x')) = φ' s := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
        rwa [hφ'_eq] at hsub
      have hφ'_cont : Continuous φ' := by
        have hl : Continuous (fun s : ℝ => consE t (x' + s • h)) := by
          have hl' : Continuous (fun s : ℝ => ((t, x' + s • h) : ℝ × E n)) := by fun_prop
          exact continuous_consE.comp hl'
        refine continuous_finsetSum _ fun i _ => ?_
        have hc1 : Continuous (fun s : ℝ => pd i.succ u (consE t (x' + s • h))) :=
          (hpd_mem i.succ).1.continuous.comp hl
        have hc2 : Continuous (fun s : ℝ => pd i.succ u (consE t (x' + s • h)) - pd i.succ u (consE t x')) :=
          hc1.sub continuous_const
        exact hc2.const_smul (h i)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv_φ s) (hφ'_cont.intervalIntegrable 0 1)
      have hrem_eq : rem t = φ 1 - φ 0 := by simp [rem, φ]; ring
      rw [hrem_eq, ← hftc]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ‖h‖ ^ 2)
        (a := (0 : ℝ)) (b := 1) (f := φ') (fun s hs => by
          rw [Set.uIoc_of_le zero_le_one] at hs
          calc ‖φ' s‖ ≤ ∑ i : Fin n, ‖h i • (pd i.succ u (consE t (x' + s • h)) - pd i.succ u (consE t x'))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ i : Fin n, ‖h‖ * (Mi i * ‖h‖) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [norm_smul]
                have hhi : ‖h i‖ ≤ ‖h‖ := by
                  have hsq : ‖h i‖ ^ 2 ≤ ‖h‖ ^ 2 := by
                    rw [EuclideanSpace.norm_sq_eq]
                    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖h j‖) (Finset.mem_univ i)
                  nlinarith [norm_nonneg (h i), norm_nonneg h]
                exact mul_le_mul hhi (hpd_diff i s ⟨hs.1.le, hs.2⟩) (norm_nonneg _) (norm_nonneg h)
            _ = M * ‖h‖ ^ 2 := by
                dsimp only [M]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring)
      simpa using hle
    have hrem_zero : ∀ t : ℝ, t ∉ Icc (-R) R → rem t = 0 := by
      intro t ht
      have hgt : R < |t| := by
        by_contra hle
        push Not at hle
        exact ht (abs_le.mp hle)
      have hu1 : u (consE t (x' + h)) = 0 := by
        by_contra hne
        have hmem := hR (subset_tsupport u hne)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        linarith [abs_le_norm_consE t (x' + h)]
      have hu2 : u (consE t x') = 0 := by
        by_contra hne
        have hmem := hR (subset_tsupport u hne)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        linarith [abs_le_norm_consE t x']
      have hpd0 : ∀ i : Fin n, pd i.succ u (consE t x') = 0 := by
        intro i
        by_contra hne
        have hmem := hR (hpd_tsupp i.succ (subset_tsupport (pd i.succ u) hne))
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        linarith [abs_le_norm_consE t x']
      simp [rem, hu1, hu2, hpd0]
    have hrem_cont : Continuous rem :=
      ((hu.1.continuous.comp (continuous_consE.comp (continuous_id.prodMk continuous_const))).sub
        (hu.1.continuous.comp (continuous_consE.comp (continuous_id.prodMk continuous_const)))).sub
        (continuous_finsetSum _ fun i _ => by
          have hc1 : Continuous (fun t : ℝ => pd i.succ u (consE t x')) :=
            (hpd_mem i.succ).1.continuous.comp (continuous_consE.comp (continuous_id.prodMk continuous_const))
          exact hc1.const_smul (h i))
    have hrem_cs : HasCompactSupport rem :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht => by
        by_contra hnot
        exact ht (hrem_zero t hnot)
    have hrem_int : Integrable (fun t : ℝ => ‖rem t‖ ^ 2) :=
      (hrem_cont.norm.pow 2).integrable_of_hasCompactSupport
        ((hrem_cs.comp_left norm_zero).comp_left (zero_pow two_ne_zero))
    have : IsFiniteMeasure (volume.restrict (Icc (-R) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    have hvol_Icc : volume.real (Icc (-R) R) = 2 * R := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    have hnorm_sq : ‖sliceLp u (x' + h) - sliceLp u x' - L h‖ ^ 2 ≤ (C * ‖h‖ ^ 2) ^ 2 := by
      rw [norm_sq_eq_integral_of_ae hrem_ae]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-R) R)
        (fun t ht => by simp [hrem_zero t ht])]
      calc ∫ t in Icc (-R) R, ‖rem t‖ ^ 2
          ≤ ∫ _ in Icc (-R) R, (M * ‖h‖ ^ 2) ^ 2 := by
            refine setIntegral_mono_on hrem_int.integrableOn (integrable_const _) measurableSet_Icc
              fun t _ => ?_
            exact sq_le_sq' (by linarith [norm_nonneg (rem t), mul_nonneg hM_nn (sq_nonneg ‖h‖)])
              (hrem_pt t)
        _ = volume.real (Icc (-R) R) * (M * ‖h‖ ^ 2) ^ 2 := by rw [setIntegral_const, smul_eq_mul]
        _ = (2 * R) * (M * ‖h‖ ^ 2) ^ 2 := by rw [hvol_Icc]
        _ = (C * ‖h‖ ^ 2) ^ 2 := by
            have hs : Real.sqrt (2 * R) ^ 2 = 2 * R := Real.sq_sqrt (by linarith)
            have hC2 : (C * ‖h‖ ^ 2) ^ 2 = Real.sqrt (2 * R) ^ 2 * (M * ‖h‖ ^ 2) ^ 2 := by
              dsimp only [C]
              ring
            rw [hC2, hs]
    nlinarith [norm_nonneg (sliceLp u (x' + h) - sliceLp u x' - L h),
      mul_nonneg hC_nn (sq_nonneg ‖h‖)]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E n) (div_pos hc (by linarith : 0 < C + 1))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hCh : C * ‖h‖ ≤ c := by
    have h1 : (C + 1) * ‖h‖ < c := by
      have := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hh
      linarith
    nlinarith [norm_nonneg h]
  calc ‖sliceLp u (x' + h) - sliceLp u x' - L h‖
      ≤ C * ‖h‖ ^ 2 := hquad h
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hCh (norm_nonneg h)

private lemma sliceLp_smooth_and_pd {n : ℕ} {u : E (n + 1) → ℂ}
    (hu : u ∈ testFunctions (univ : Set (E (n + 1)))) :
    ContDiff ℝ ∞ (sliceLp u) ∧ ∀ i : Fin n, pd i (sliceLp u) = sliceLp (pd i.succ u) := by
  have hcontDiff : ∀ k : ℕ, ∀ v : E (n + 1) → ℂ,
      v ∈ testFunctions (univ : Set (E (n + 1))) → ContDiff ℝ (k : WithTop ℕ∞) (sliceLp v) := by
    intro k
    induction k with
    | zero =>
      intro v hv
      rw [Nat.cast_zero, contDiff_zero]
      have hd : Differentiable ℝ (sliceLp v) := fun x' => (hasFDerivAt_sliceLp hv x').differentiableAt
      exact hd.continuous
    | succ k ih =>
      intro v hv
      have hdiff : Differentiable ℝ (sliceLp v) := fun x' => (hasFDerivAt_sliceLp hv x').differentiableAt
      have hfderiv_eq : fderiv ℝ (sliceLp v) =
          fun x' => ∑ i : Fin n, smulRightCLM (coordCLM i) (sliceLp (pd i.succ v) x') := by
        ext1 x'
        rw [(hasFDerivAt_sliceLp hv x').fderiv]
        rfl
      have hcd_fderiv : ContDiff ℝ (k : WithTop ℕ∞) (fderiv ℝ (sliceLp v)) := by
        rw [hfderiv_eq]
        refine contDiff_finset_sum_aux Finset.univ fun i _ => ?_
        exact (smulRightCLM (coordCLM i)).contDiff.comp (ih (pd i.succ v) (pd_mem_testFunctions_univ hv i.succ).1)
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      exact ⟨hdiff, fun h => absurd h (by simp), hcd_fderiv⟩
  refine ⟨contDiff_infty.mpr fun k => hcontDiff k u hu, fun i => ?_⟩
  ext1 x'
  change fderiv ℝ (sliceLp u) x' (EuclideanSpace.single i 1) = _
  rw [(hasFDerivAt_sliceLp hu x').fderiv, clm_sum_apply, Finset.sum_eq_single i]
  · change (EuclideanSpace.single i (1 : ℝ) : E n) i • sliceLp (pd i.succ u) x' = _
    rw [single_apply_eq]
    simp
  · intro j _ hj
    change (EuclideanSpace.single i (1 : ℝ) : E n) j • sliceLp (pd j.succ u) x' = _
    rw [single_apply_eq]
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma sliceLp_mem_vecTestFunctions {n : ℕ} {u : E (n + 1) → ℂ}
    (hu : u ∈ testFunctions (univ : Set (E (n + 1)))) :
    sliceLp u ∈ vecTestFunctions n H1 :=
  ⟨(sliceLp_smooth_and_pd hu).1, hasCompactSupport_sliceLp hu.1.continuous hu.2.1⟩

private lemma norm_sliceLp_sq {n : ℕ} {u : E (n + 1) → ℂ}
    (hc : Continuous u) (hcs : HasCompactSupport u) (x' : E n) :
    ‖sliceLp u x'‖ ^ 2 = ∫ t : ℝ, ‖u (consE t x')‖ ^ 2 := by
  rw [sliceLp_eq_toLp hc hcs, norm_toLp_sq_real]

private lemma mass_sliceLp {n : ℕ} {u : E (n + 1) → ℂ}
    (hu : u ∈ testFunctions (univ : Set (E (n + 1)))) :
    mass (sliceLp u) = mass u := by
  unfold mass
  simp_rw [norm_sliceLp_sq hu.1.continuous hu.2.1]
  have hint : Integrable (fun x : E (n + 1) => ‖u x‖ ^ 2) :=
    (hu.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((hu.2.1.comp_left norm_zero).comp_left (zero_pow two_ne_zero))
  exact (integral_consE hint).2

private lemma energy_sliceLp {n : ℕ} {u : E (n + 1) → ℂ}
    (hu : u ∈ testFunctions (univ : Set (E (n + 1)))) :
    energy (sliceLp u) + ∫ x' : E n, ∫ t : ℝ, ‖pd 0 u (consE t x')‖ ^ 2 = energy u := by
  have hpd_mem : ∀ j : Fin (n + 1), pd j u ∈ testFunctions (univ : Set (E (n + 1))) :=
    fun j => (pd_mem_testFunctions_univ hu j).1
  have hint : ∀ j : Fin (n + 1), Integrable (fun x : E (n + 1) => ‖pd j u x‖ ^ 2) := fun j =>
    ((hpd_mem j).1.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (((hpd_mem j).2.1.comp_left norm_zero).comp_left (zero_pow two_ne_zero))
  have hpd_slice := (sliceLp_smooth_and_pd hu).2
  have he1 : energy (sliceLp u) = ∑ i : Fin n, ∫ x : E (n + 1), ‖pd i.succ u x‖ ^ 2 := by
    unfold energy gradSq
    have hpt : ∀ x' : E n, ∑ i : Fin n, ‖pd i (sliceLp u) x'‖ ^ 2 =
        ∑ i : Fin n, ∫ t : ℝ, ‖pd i.succ u (consE t x')‖ ^ 2 := fun x' =>
      Finset.sum_congr rfl fun i _ => by
        rw [hpd_slice i, norm_sliceLp_sq (hpd_mem i.succ).1.continuous (hpd_mem i.succ).2.1]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ => (integral_consE (hint i.succ)).1]
    exact Finset.sum_congr rfl fun i _ => (integral_consE (hint i.succ)).2
  have he0 : ∫ x' : E n, ∫ t : ℝ, ‖pd 0 u (consE t x')‖ ^ 2 = ∫ x : E (n + 1), ‖pd 0 u x‖ ^ 2 :=
    (integral_consE (hint 0)).2
  rw [he1, he0]
  unfold energy gradSq
  rw [integral_finsetSum _ fun j _ => hint j, Fin.sum_univ_succ, add_comm]

private lemma inner_sineLp_sliceLp {n : ℕ} {u : E (n + 1) → ℂ}
    (hc : Continuous u) (hcs : HasCompactSupport u) (a l : ℝ) (k : ℕ) (x' : E n) :
    inner ℂ (sineLp a l k) (sliceLp u x') = ∫ t : ℝ, (sineFun a l k t : ℂ) * u (consE t x') := by
  unfold sineLp
  rw [sliceLp_eq_toLp hc hcs, inner_toLp_real]
  simp [Complex.conj_ofReal]

/-! ### Pointwise slice form bound from `interval_form_bound` -/

private lemma deriv_slice_eq_pd_zero {n : ℕ} {u : E (n + 1) → ℂ} (hu : ContDiff ℝ ∞ u)
    (x' : E n) (t : ℝ) :
    deriv (fun s => u (consE s x')) t = pd 0 u (consE t x') := by
  have hcons : HasDerivAt (fun s : ℝ => consE s x') (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) t := by
    have heq : (fun s : ℝ => consE s x') =
        fun s : ℝ => consE 0 x' + s • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) :=
      funext fun s => consE_eq_add_smul_single s x'
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))).const_add (consE 0 x')
  have hcomp : HasDerivAt (fun s => u (consE s x')) (fderiv ℝ u (consE t x') (EuclideanSpace.single 0 1)) t :=
    (hu.differentiable (by simp) (consE t x')).hasFDerivAt.comp_hasDerivAt t hcons
  exact hcomp.deriv

private lemma not_mem_compact_outside_runs {n : ℕ} {h : ℝ} (hh : 0 < h)
    {K : Set (E (n + 1))} {Z : Finset (Fin (n + 1) → ℤ)}
    (hZK : ∀ z, (closedCube h z ∩ K).Nonempty → z ∈ Z)
    {x' : E n} {z' : Fin n → ℤ} (hx' : x' ∈ closedCube h z')
    {S : Finset ℤ} (hS : ∀ j, j ∈ S ↔ Fin.cons j z' ∈ Z)
    {t : ℝ} (ht : t ∉ ⋃ a ∈ runStarts S, Ioo (h * (a : ℝ)) (h * (runEnd S a : ℝ))) :
    consE t x' ∉ K := by
  have hex : ∃ j : ℤ, j ∉ S ∧ h * (j : ℝ) ≤ t ∧ t ≤ h * ((j : ℝ) + 1) := by
    set j := ⌊t / h⌋
    have hj1 : h * (j : ℝ) ≤ t := by
      have := (le_div_iff₀ hh).mp (Int.floor_le (t / h))
      linarith
    have hj2 : t < h * ((j : ℝ) + 1) := by
      have := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (t / h))
      linarith
    by_cases hjS : j ∈ S
    · obtain ⟨a, ha, haj, hj_end⟩ := exists_runStart_of_mem hjS
      have ha_le : h * (a : ℝ) ≤ h * (j : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast haj) hh.le
      have hend_ge : h * ((j : ℝ) + 1) ≤ h * (runEnd S a : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : j + 1 ≤ runEnd S a)) hh.le
      have ht_not : t ∉ Ioo (h * (a : ℝ)) (h * (runEnd S a : ℝ)) :=
        fun hmem => ht (mem_biUnion ha hmem)
      have ht_eq : t = h * (a : ℝ) := by
        by_contra hne
        have hlt : h * (a : ℝ) < t := lt_of_le_of_ne (ha_le.trans hj1) (Ne.symm hne)
        exact ht_not ⟨hlt, hj2.trans_le hend_ge⟩
      refine ⟨a - 1, (Finset.mem_filter.mp ha).2, ?_, ?_⟩
      · push_cast; linarith
      · push_cast; linarith
    · exact ⟨j, hjS, hj1, hj2.le⟩
  obtain ⟨j, hjS, hj1, hj2⟩ := hex
  intro hmemK
  have hcube : consE t x' ∈ closedCube h (Fin.cons j z') := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa [consE] using And.intro hj1 hj2
    · intro k
      simpa [consE] using hx' k
  have hjZ : Fin.cons j z' ∈ Z := hZK _ ⟨consE t x', hcube, hmemK⟩
  exact hjS ((hS j).mpr hjZ)

private lemma slice_interval_bound {n : ℕ} {h : ℝ} (hh : 0 < h)
    {K : Set (E (n + 1))} (hK : IsCompact K)
    {Z : Finset (Fin (n + 1) → ℤ)} (hZK : ∀ z, (closedCube h z ∩ K).Nonempty → z ∈ Z)
    {u : E (n + 1) → ℂ} (hu : u ∈ testFunctions (univ : Set (E (n + 1)))) (huK : tsupport u ⊆ K)
    {x' : E n} {z' : Fin n → ℤ} (hx' : x' ∈ closedCube h z')
    {S : Finset ℤ} (hS : ∀ j, j ∈ S ↔ Fin.cons j z' ∈ Z)
    {M : ℕ} (hM : ∀ a ∈ runStarts S, h * (runLen S a : ℝ) ≤ Real.pi * ((M : ℝ) + 1)) :
    (∫ t : ℝ, ‖u (consE t x')‖ ^ 2) -
      ∑ a ∈ runStarts S, ∑ k ∈ Finset.range M,
        max (1 - (Real.pi * ((k : ℝ) + 1) / (h * (runLen S a : ℝ))) ^ 2) 0 *
          ‖∫ t : ℝ, (sineFun (h * (a : ℝ)) (h * (runLen S a : ℝ)) k t : ℂ) * u (consE t x')‖ ^ 2
    ≤ ∫ t : ℝ, ‖pd 0 u (consE t x')‖ ^ 2 := by
  let f : ℝ → ℂ := fun t => u (consE t x')
  have hf_cd : ContDiff ℝ ∞ f :=
    hu.1.comp ((consELinear n).toContinuousLinearMap.contDiff.comp (contDiff_id.prodMk contDiff_const))
  have hf_out : ∀ t, t ∉ ⋃ a ∈ runStarts S, Ioo (h * (a : ℝ)) (h * (runEnd S a : ℝ)) →
      f t = 0 ∧ pd 0 u (consE t x') = 0 := by
    intro t ht
    have hnotK := not_mem_compact_outside_runs hh hZK hx' hS ht
    constructor
    · by_contra hne
      exact hnotK (huK (subset_tsupport u hne))
    · by_contra hne
      exact hnotK (huK ((pd_mem_testFunctions_univ hu 0).2 (subset_tsupport (pd 0 u) hne)))
  have hdisj : (runStarts S : Set ℤ).PairwiseDisjoint
      (fun a => Ioo (h * (a : ℝ)) (h * (runEnd S a : ℝ))) :=
    fun a₁ h₁ a₂ h₂ hne => run_disjoint h₁ h₂ hne hh
  have hint_u : Integrable (fun t : ℝ => ‖u (consE t x')‖ ^ 2) :=
    (slice_memLp hu.1.continuous hu.2.1 x').norm.integrable_sq
  have hpd0 := (pd_mem_testFunctions_univ hu 0).1
  have hint_pd : Integrable (fun t : ℝ => ‖pd 0 u (consE t x')‖ ^ 2) :=
    (slice_memLp hpd0.1.continuous hpd0.2.1 x').norm.integrable_sq
  have hsum_u : ∫ t : ℝ, ‖u (consE t x')‖ ^ 2 =
      ∑ a ∈ runStarts S, ∫ t in Ioo (h * (a : ℝ)) (h * (runEnd S a : ℝ)), ‖u (consE t x')‖ ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := ⋃ a ∈ runStarts S, Ioo (h * (a : ℝ)) (h * (runEnd S a : ℝ))) (fun t ht => by
        have h0 : u (consE t x') = 0 := (hf_out t ht).1
        rw [h0]
        simp)]
    exact integral_biUnion_finset (runStarts S) (fun _ _ => measurableSet_Ioo) hdisj
      (fun _ _ => hint_u.integrableOn)
  have hsum_pd : ∫ t : ℝ, ‖pd 0 u (consE t x')‖ ^ 2 =
      ∑ a ∈ runStarts S, ∫ t in Ioo (h * (a : ℝ)) (h * (runEnd S a : ℝ)), ‖pd 0 u (consE t x')‖ ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := ⋃ a ∈ runStarts S, Ioo (h * (a : ℝ)) (h * (runEnd S a : ℝ))) (fun t ht => by
        have h0 : pd 0 u (consE t x') = 0 := (hf_out t ht).2
        rw [h0]
        simp)]
    exact integral_biUnion_finset (runStarts S) (fun _ _ => measurableSet_Ioo) hdisj
      (fun _ _ => hint_pd.integrableOn)
  rw [hsum_u, hsum_pd, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  set l : ℝ := h * (runLen S a : ℝ)
  have hl : 0 < l := mul_pos hh (Nat.cast_pos.mpr (runLen_pos (Finset.mem_filter.mp ha).1))
  have hend : h * (a : ℝ) + l = h * (runEnd S a : ℝ) := by
    simp only [l, runEnd, Int.cast_add, Int.cast_natCast]
    ring
  let fa : ℝ → ℂ := (Ioo (h * (a : ℝ)) (h * (a : ℝ) + l)).indicator f
  have hfa_cd : ContDiff ℝ 1 fa := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht_in : t ∈ Ioo (h * (a : ℝ)) (h * (a : ℝ) + l)
    · have hev : fa =ᶠ[𝓝 t] f := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_in] with s hs
        exact Set.indicator_of_mem hs f
      exact ((hf_cd.of_le (by simp)).contDiffAt).congr_of_eventuallyEq hev
    · by_cases ht_out : t ∈ (Icc (h * (a : ℝ)) (h * (a : ℝ) + l))ᶜ
      · have hev : fa =ᶠ[𝓝 t] 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht_out] with s hs
          exact Set.indicator_of_notMem (fun hmem => hs (Ioo_subset_Icc_self hmem)) f
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have ht_not_union : t ∉ ⋃ a' ∈ runStarts S, Ioo (h * (a' : ℝ)) (h * (runEnd S a' : ℝ)) := by
          simp only [mem_iUnion, exists_prop, not_exists, not_and]
          intro a' ha' ht'
          by_cases heq : a' = a
          · subst heq; rw [← hend] at ht'; exact ht_in ht'
          · simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at ht_out
            push Not at ht_out
            rcases lt_or_gt_of_ne heq with hlt | hgt
            · have hle : (runEnd S a' : ℝ) ≤ (a : ℝ) := by exact_mod_cast runEnd_le_of_lt ha hlt
              have : h * (runEnd S a' : ℝ) ≤ h * (a : ℝ) := mul_le_mul_of_nonneg_left hle hh.le
              linarith [ht'.2, ht_out.1]
            · have hle : (runEnd S a : ℝ) ≤ (a' : ℝ) := by exact_mod_cast runEnd_le_of_lt ha' hgt
              have : h * (runEnd S a : ℝ) ≤ h * (a' : ℝ) := mul_le_mul_of_nonneg_left hle hh.le
              linarith [ht'.1, ht_out.2, hend]
        have hnotK : consE t x' ∉ K := not_mem_compact_outside_runs hh hZK hx' hS ht_not_union
        have hopen : IsOpen {s : ℝ | consE s x' ∉ K} :=
          hK.isClosed.isOpen_compl.preimage (continuous_consE.comp (continuous_id.prodMk continuous_const))
        have hev : fa =ᶠ[𝓝 t] 0 := by
          filter_upwards [hopen.mem_nhds hnotK] with s hs
          have hfs : f s = 0 := by
            by_contra hne
            exact hs (huK (subset_tsupport u hne))
          simp [fa, hfs]
        exact contDiffAt_const.congr_of_eventuallyEq hev
  have hbound := interval_form_bound hl hfa_cd (fun t ht => Set.indicator_of_notMem ht f) (hM a ha)
  rw [hend] at hbound
  have h1 : ∫ t in Ioo (h * (a : ℝ)) (h * (runEnd S a : ℝ)), ‖fa t‖ ^ 2 =
      ∫ t in Ioo (h * (a : ℝ)) (h * (runEnd S a : ℝ)), ‖u (consE t x')‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [← hend] at ht
    simp [fa, f, Set.indicator_of_mem ht]
  have h2 : ∀ k : ℕ,
      ∫ t : ℝ, (sineFun (h * (a : ℝ)) l k t : ℂ) * fa t =
      ∫ t : ℝ, (sineFun (h * (a : ℝ)) l k t : ℂ) * u (consE t x') := by
    intro k
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Ioo (h * (a : ℝ)) (h * (a : ℝ) + l)
    · simp [fa, f, Set.indicator_of_mem ht]
    · simp [sineFun, ht]
  have h3 : ∫ t in Ioo (h * (a : ℝ)) (h * (runEnd S a : ℝ)), ‖deriv fa t‖ ^ 2 =
      ∫ t in Ioo (h * (a : ℝ)) (h * (runEnd S a : ℝ)), ‖pd 0 u (consE t x')‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [← hend] at ht
    have hev : fa =ᶠ[𝓝 t] f := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact Set.indicator_of_mem hs f
    rw [hev.deriv_eq, deriv_slice_eq_pd_zero hu.1 x' t]
  rw [h1, h3] at hbound
  simp only [h2] at hbound
  exact hbound

/-! ### Reindexing finite sums and Schrödinger value comparison -/

private lemma sum_fin_ite_lt {α : Type*} [AddCommMonoid α] {m k : ℕ} (hk : k ≤ m)
    (f : Fin k → α) :
    ∑ i : Fin m, (if hi : i.1 < k then f ⟨i.1, hi⟩ else 0) = ∑ j : Fin k, f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < k)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < k),
      (if hi : i.1 < k then f ⟨i.1, hi⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact dite_eq_right hi
  rw [h0, add_zero]
  symm
  refine Finset.sum_bij (fun j _ => Fin.castLE hk j) ?_ ?_ ?_ ?_
  · intro j _; simp [Fin.castLE]
  · intro j₁ _ j₂ _ h; exact Fin.castLE_injective hk h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _; simp [Fin.castLE]

private lemma integrable_potential_term {n m : ℕ} {w : Fin m → E n → ℝ} {e : Fin m → E n → H1}
    (hw_meas : ∀ i, Measurable (w i)) (he_meas : ∀ i, StronglyMeasurable (e i))
    (hw_nonneg : ∀ i x', 0 ≤ w i x') (hw_le_one : ∀ i x', w i x' ≤ 1)
    (horth : ∀ x', Orthonormal ℂ fun i => e i x')
    {v : E n → H1} (hv : v ∈ vecTestFunctions n H1) :
    Integrable (fun x' : E n => ∑ i : Fin m, w i x' * ‖inner ℂ (e i x') (v x')‖ ^ 2) := by
  have hdom : Integrable (fun x' : E n => (m : ℝ) * ‖v x'‖ ^ 2) :=
    ((hv.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((hv.2.comp_left norm_zero).comp_left (zero_pow two_ne_zero))).const_mul (m : ℝ)
  have hsm : StronglyMeasurable (fun x' : E n => ∑ i : Fin m, w i x' * ‖inner ℂ (e i x') (v x')‖ ^ 2) := by
    have heq : (fun x' : E n => ∑ i : Fin m, w i x' * ‖inner ℂ (e i x') (v x')‖ ^ 2) =
        ∑ i : Fin m, fun x' : E n => w i x' * ‖inner ℂ (e i x') (v x')‖ ^ 2 := by
      ext x'; simp
    rw [heq]
    refine Finset.stronglyMeasurable_sum Finset.univ fun i _ => ?_
    exact (hw_meas i).stronglyMeasurable.mul
      (((he_meas i).inner (𝕜 := ℂ) hv.1.continuous.stronglyMeasurable).norm.pow 2)
  refine hdom.mono' hsm.aestronglyMeasurable (ae_of_all _ fun x' => ?_)
  have hnonneg : 0 ≤ ∑ i : Fin m, w i x' * ‖inner ℂ (e i x') (v x')‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw_nonneg i x') (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc ∑ i : Fin m, w i x' * ‖inner ℂ (e i x') (v x')‖ ^ 2
      ≤ ∑ _i : Fin m, ‖v x'‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hcs : ‖inner ℂ (e i x') (v x')‖ ≤ ‖v x'‖ := by
          have := norm_inner_le_norm (𝕜 := ℂ) (e i x') (v x')
          rwa [(horth x').1 i, one_mul] at this
        have hsq : ‖inner ℂ (e i x') (v x')‖ ^ 2 ≤ ‖v x'‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (inner ℂ (e i x') (v x')), norm_nonneg (v x')]) hcs
        calc w i x' * ‖inner ℂ (e i x') (v x')‖ ^ 2
            ≤ 1 * ‖v x'‖ ^ 2 := mul_le_mul (hw_le_one i x') hsq (sq_nonneg _) zero_le_one
          _ = ‖v x'‖ ^ 2 := one_mul _
    _ = (m : ℝ) * ‖v x'‖ ^ 2 := by simp

private lemma schrodingerValue_bddBelow {n m : ℕ} {w : Fin m → E n → ℝ} {e : Fin m → E n → H1}
    (hw_meas : ∀ i, Measurable (w i)) (he_meas : ∀ i, StronglyMeasurable (e i))
    (hw_nonneg : ∀ i x', 0 ≤ w i x') (hw_le_one : ∀ i x', w i x' ≤ 1)
    (horth : ∀ x', Orthonormal ℂ fun i => e i x') (k : ℕ) :
    BddBelow {μ : ℝ | ∃ V : Submodule ℂ (E n → H1), V ≤ vecTestFunctions n H1 ∧
      Module.finrank ℂ V = k + 1 ∧
      ∀ v ∈ V, energy v - ∫ x', ∑ i, w i x' * ‖inner ℂ (e i x') (v x')‖ ^ 2 ≤ μ * mass v} := by
  refine ⟨-(m : ℝ), ?_⟩
  rintro μ ⟨V, hV, hdim, hbound⟩
  have hnt : Nontrivial V := nontrivial_of_finrank_eq_succ hdim
  obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : V)
  have hv_ne : v ≠ 0 := fun h0 => hne (Subtype.ext h0)
  have hv_tf := hV hv
  have hmass_pos : 0 < mass v := mass_pos_of_ne_zero hv_tf.1.continuous hv_tf.2 hv_ne
  have henergy_nn : 0 ≤ energy v :=
    integral_nonneg fun x' => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpot_le : ∫ x' : E n, ∑ i : Fin m, w i x' * ‖inner ℂ (e i x') (v x')‖ ^ 2 ≤ (m : ℝ) * mass v := by
    have hdom : Integrable (fun x' : E n => (m : ℝ) * ‖v x'‖ ^ 2) :=
      ((hv_tf.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
        ((hv_tf.2.comp_left norm_zero).comp_left (zero_pow two_ne_zero))).const_mul (m : ℝ)
    calc ∫ x' : E n, ∑ i : Fin m, w i x' * ‖inner ℂ (e i x') (v x')‖ ^ 2
        ≤ ∫ x' : E n, (m : ℝ) * ‖v x'‖ ^ 2 := by
          refine integral_mono
            (integrable_potential_term hw_meas he_meas hw_nonneg hw_le_one horth hv_tf) hdom fun x' => ?_
          calc ∑ i : Fin m, w i x' * ‖inner ℂ (e i x') (v x')‖ ^ 2
              ≤ ∑ _i : Fin m, ‖v x'‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hcs : ‖inner ℂ (e i x') (v x')‖ ≤ ‖v x'‖ := by
                  have := norm_inner_le_norm (𝕜 := ℂ) (e i x') (v x')
                  rwa [(horth x').1 i, one_mul] at this
                have hsq : ‖inner ℂ (e i x') (v x')‖ ^ 2 ≤ ‖v x'‖ ^ 2 :=
                  sq_le_sq' (by linarith [norm_nonneg (inner ℂ (e i x') (v x')), norm_nonneg (v x')]) hcs
                calc w i x' * ‖inner ℂ (e i x') (v x')‖ ^ 2
                    ≤ 1 * ‖v x'‖ ^ 2 := mul_le_mul (hw_le_one i x') hsq (sq_nonneg _) zero_le_one
                  _ = ‖v x'‖ ^ 2 := one_mul _
            _ = (m : ℝ) * ‖v x'‖ ^ 2 := by simp
      _ = (m : ℝ) * mass v := integral_const_mul _ _
  have hmul : -(m : ℝ) * mass v ≤ μ * mass v := by
    have := hbound v hv
    linarith
  exact le_of_mul_le_mul_right hmul hmass_pos

/-! ### Finite-`N`, `ε > 0` bound -/

set_option maxHeartbeats 1000000 in
private lemma finite_sum_bound {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 3 / 2 ≤ γ)
    (hLW : LaptevWeidl γ n) {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {T : Set (E n)} (hT : IsOpen T) (hTne : T.Nonempty) (hTvol : volume T ≠ ⊤)
    {α α' : ℝ} (hα : α < α') (hsec : ∀ x' ∈ T, ∀ t ∈ Icc α α', consE t x' ∈ Ω)
    {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hm : ∀ l : ℝ, α' - α - 1 ≤ l → 0 < l → m₀ ≤ intervalDeficit (γ + n / 2) l)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∑ k ∈ Finset.range N, (max (1 - ε - dirichletEigenvalue Ω k) 0) ^ γ
      ≤ weylConst γ (n + 1) * volume.real Ω - weylConst γ n * (volume.real T - ε) * m₀ := by
  have hγ_pos : 0 < γ := by linarith
  have hβ_ge : 1 ≤ γ + (n : ℝ) / 2 := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hβ_pos : 0 < γ + (n : ℝ) / 2 := by linarith
  have hΩvol : volume Ω ≠ ⊤ := hbdd.measure_lt_top.ne
  have hΩne : Ω.Nonempty := by
    obtain ⟨x', hx'⟩ := hTne
    exact ⟨consE α x', hsec x' hx' α ⟨le_rfl, hα.le⟩⟩
  -- Step 1: Choose near-optimal subspaces V_k for k < N
  have hexV : ∀ k : Fin N, ∃ V : Submodule ℂ (E (n + 1) → ℂ),
      V ≤ testFunctions Ω ∧ Module.finrank ℂ V = k.1 + 1 ∧
      ∀ u ∈ V, energy u ≤ (dirichletEigenvalue Ω k.1 + ε) * mass u :=
    fun k => exists_subspace_eigenvalue (by omega) hΩ hΩne hΩvol k.1 hε
  choose V hV_sub hV_dim hV_bound using hexV
  obtain ⟨K₁, hK₁_comp, hK₁_sub, hK₁_supp⟩ := exists_compact_support_subspaces N V hV_sub hV_dim
  -- Step 2: Compact T' ⊆ T and total compact set K ⊆ Ω
  obtain ⟨T', hT'_comp, hT'_sub, hT'_vol⟩ := exists_isCompact_subset_of_isOpen hT hTvol hε
  let K₂ : Set (E (n + 1)) := (fun p : ℝ × E n => consE p.1 p.2) '' (Icc α α' ×ˢ T')
  have hK₂_comp : IsCompact K₂ := (isCompact_Icc.prod hT'_comp).image continuous_consE
  have hK₂_sub : K₂ ⊆ Ω := by
    rintro _ ⟨⟨t, x'⟩, ⟨ht, hx'⟩, rfl⟩
    exact hsec x' (hT'_sub hx') t ht
  let K : Set (E (n + 1)) := K₁ ∪ K₂
  have hK_comp : IsCompact K := hK₁_comp.union hK₂_comp
  have hK_sub : K ⊆ Ω := union_subset hK₁_sub hK₂_sub
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK_comp.exists_thickening_subset_open hΩ hK_sub
  -- Step 3: Mesh size h > 0 and grid Z
  set h : ℝ := δ / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ))
  have hsqrt_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hh : 0 < h := div_pos hδ_pos (by positivity)
  have hdiam : Real.sqrt ((n + 1 : ℕ) : ℝ) * h < δ := by
    have : Real.sqrt ((n + 1 : ℕ) : ℝ) * h = δ / 2 := by
      dsimp only [h]; field_simp
    linarith
  let Z : Finset (Fin (n + 1) → ℤ) := (finite_closedCube_subset hh hbdd).toFinset
  have hZ_iff : ∀ z, z ∈ Z ↔ closedCube h z ⊆ Ω := fun z => Set.Finite.mem_toFinset _
  have hZK : ∀ z, (closedCube h z ∩ K).Nonempty → z ∈ Z := by
    intro z ⟨x, hx_cube, hx_K⟩
    rw [hZ_iff]
    intro y hy_cube
    have hdist : dist y x < δ := (dist_le_of_mem_closedCube hh hy_cube hx_cube).trans_lt hdiam
    exact hδ_sub (Metric.ball_subset_thickening hx_K δ hdist)
  let Z' : Finset (Fin n → ℤ) := Z.image Fin.tail
  let J : (Fin n → ℤ) → Finset ℤ :=
    fun z' => (Z.filter (fun z => Fin.tail z = z')).image (fun z => z 0)
  have hJ_iff : ∀ z' j, j ∈ J z' ↔ Fin.cons j z' ∈ Z := by
    intro z' j
    simp only [J, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨z, ⟨hzZ, hzt⟩, rfl⟩
      rwa [← hzt, Fin.cons_self_tail]
    · intro hcons
      exact ⟨Fin.cons j z', ⟨hcons, by simp⟩, by simp⟩
  have hJ_empty : ∀ z', z' ∉ Z' → J z' = ∅ := by
    intro z' hz'
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have hcons := (hJ_iff z' j).mp hj
    exact hz' (Finset.mem_image.mpr ⟨Fin.cons j z', hcons, by simp⟩)
  have hJ_card_le : ∀ z', (J z').card ≤ Z.card := by
    intro z'
    calc (J z').card ≤ (Z.filter (fun z => Fin.tail z = z')).card := Finset.card_image_le
      _ ≤ Z.card := Finset.card_filter_le _ _
  have hsum_J_card : ∑ z' ∈ Z', (J z').card = Z.card := by
    have hfib : ∀ z', (J z').card = (Z.filter (fun z => Fin.tail z = z')).card := by
      intro z'
      refine Finset.card_image_of_injOn ?_
      intro z₁ hz₁ z₂ hz₂ h0
      simp only [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      dsimp only at h0
      rw [← Fin.cons_self_tail z₁, ← Fin.cons_self_tail z₂, h0, hz₁.2, hz₂.2]
    simp_rw [hfib]
    exact (Finset.card_eq_sum_card_fiberwise (fun _ hz => Finset.mem_image_of_mem _ hz)).symm
  -- Step 4: Mode cutoff M, rank m, filler offset R_far, and potential (w, e)
  set M : ℕ := ⌈(h * (Z.card : ℝ) + 1) / Real.pi⌉₊
  have hM_bound : ∀ z' a, a ∈ runStarts (J z') → h * (runLen (J z') a : ℝ) ≤ Real.pi * ((M : ℝ) + 1) := by
    intro z' a ha
    have hlen_le : runLen (J z') a ≤ Z.card := by
      calc runLen (J z') a ≤ ∑ a' ∈ runStarts (J z'), runLen (J z') a' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
        _ = (J z').card := sum_runLen_eq_card (J z')
        _ ≤ Z.card := hJ_card_le z'
    have h1 : h * (runLen (J z') a : ℝ) ≤ h * (Z.card : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hlen_le) hh.le
    have h2 : (h * (Z.card : ℝ) + 1) / Real.pi ≤ (M : ℝ) := Nat.le_ceil _
    have h3 : h * (Z.card : ℝ) + 1 ≤ Real.pi * (M : ℝ) := by
      have := (div_le_iff₀ Real.pi_pos).mp h2
      linarith
    linarith [Real.pi_pos]
  set m : ℕ := Z.card * M
  let P : (Fin n → ℤ) → Finset (ℤ × ℕ) := fun z' => runStarts (J z') ×ˢ Finset.range M
  have hP_card_le : ∀ z', (P z').card ≤ m := by
    intro z'
    rw [Finset.card_product, Finset.card_range]
    have hrs : (runStarts (J z')).card ≤ (J z').card := Finset.card_filter_le _ _
    exact Nat.mul_le_mul_right M (hrs.trans (hJ_card_le z'))
  let eP : ∀ z', Fin (P z').card ≃ P z' := fun z' => (P z').equivFin.symm
  set R_far : ℝ := ((Z.sup (fun z => (z 0).natAbs + 1) : ℕ) : ℝ) * h + 1
  have hR_far : ∀ z' a, a ∈ runStarts (J z') → h * (runEnd (J z') a : ℝ) ≤ R_far := by
    intro z' a ha
    have hpos : 0 < runLen (J z') a := runLen_pos (Finset.mem_filter.mp ha).1
    have hmem_last : runEnd (J z') a - 1 ∈ J z' :=
      mem_of_mem_run (a := a) (by unfold runEnd; omega) (by omega)
    have hcons_Z : Fin.cons (runEnd (J z') a - 1) z' ∈ Z := (hJ_iff z' _).mp hmem_last
    have hle_sup : (runEnd (J z') a - 1).natAbs + 1 ≤ Z.sup (fun z => (z 0).natAbs + 1) := by
      have := Finset.le_sup (f := fun z => (z 0).natAbs + 1) hcons_Z
      simpa using this
    have hend_le : (runEnd (J z') a : ℝ) ≤ ((Z.sup (fun z => (z 0).natAbs + 1) : ℕ) : ℝ) := by
      have h1 : runEnd (J z') a - 1 ≤ ((runEnd (J z') a - 1).natAbs : ℤ) := Int.le_natAbs
      have hle_sup_z : (((runEnd (J z') a - 1).natAbs + 1 : ℕ) : ℤ) ≤
          ((Z.sup (fun z => (z 0).natAbs + 1) : ℕ) : ℤ) := by exact_mod_cast hle_sup
      push_cast at hle_sup_z
      have h2 : runEnd (J z') a ≤ ((Z.sup (fun z => (z 0).natAbs + 1) : ℕ) : ℤ) := by omega
      exact_mod_cast h2
    have h3 : h * (runEnd (J z') a : ℝ) ≤ h * ((Z.sup (fun z => (z 0).natAbs + 1) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hend_le hh.le
    dsimp only [R_far]
    linarith
  let w_cell : (Fin n → ℤ) → Fin m → ℝ := fun z' i =>
    if hi : i.1 < (P z').card then
      max (1 - (Real.pi * (((eP z' ⟨i.1, hi⟩).1.2 : ℝ) + 1) /
        (h * (runLen (J z') (eP z' ⟨i.1, hi⟩).1.1 : ℝ))) ^ 2) 0
    else 0
  let e_cell : (Fin n → ℤ) → Fin m → H1 := fun z' i =>
    if hi : i.1 < (P z').card then
      sineLp (h * ((eP z' ⟨i.1, hi⟩).1.1 : ℝ)) (h * (runLen (J z') (eP z' ⟨i.1, hi⟩).1.1 : ℝ))
        (eP z' ⟨i.1, hi⟩).1.2
    else sineLp (R_far + (i.1 : ℝ)) 1 0
  let w : Fin m → E n → ℝ := fun i x' => w_cell (cellIdx h x') i
  let e : Fin m → E n → H1 := fun i x' => e_cell (cellIdx h x') i
  have hP_empty : ∀ z', z' ∉ Z' → (P z').card = 0 := by
    intro z' hz'
    simp [P, runStarts, hJ_empty z' hz']
  -- Step 5: Verify LaptevWeidl hypotheses for (w, e)
  have hw_eq_sum : ∀ i x', w i x' = ∑ z' ∈ Z', (halfCube h z').indicator (fun _ => w_cell z' i) x' := by
    intro i x'
    by_cases hmem : cellIdx h x' ∈ Z'
    · rw [Finset.sum_eq_single (cellIdx h x')]
      · rw [Set.indicator_of_mem ((mem_halfCube_iff hh _ _).mpr rfl)]
      · intro z' _ hne
        rw [Set.indicator_of_notMem (fun hx => hne ((mem_halfCube_iff hh _ _).mp hx).symm)]
      · intro hnot; exact absurd hmem hnot
    · have h0 : w i x' = 0 := by
        simp [w, w_cell, hP_empty _ hmem]
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun z' hz' => ?_
      rw [Set.indicator_of_notMem]
      intro hx
      exact hmem (((mem_halfCube_iff hh _ _).mp hx).symm ▸ hz')
  have hw_meas : ∀ i, Measurable (w i) := by
    intro i
    have heq : w i = fun x' => ∑ z' ∈ Z', (halfCube h z').indicator (fun _ => w_cell z' i) x' :=
      funext (hw_eq_sum i)
    rw [heq]
    exact Finset.measurable_sum Z' fun z' _ => measurable_const.indicator (measurableSet_halfCube h z')
  have he_meas : ∀ i, StronglyMeasurable (e i) := by
    intro i
    have heq : e i = (fun _ : E n => sineLp (R_far + (i.1 : ℝ)) 1 0) +
        ∑ z' ∈ Z', (halfCube h z').indicator (fun _ => e_cell z' i - sineLp (R_far + (i.1 : ℝ)) 1 0) := by
      ext x'
      rw [Pi.add_apply, Finset.sum_apply]
      by_cases hmem : cellIdx h x' ∈ Z'
      · rw [Finset.sum_eq_single (cellIdx h x')]
        · rw [Set.indicator_of_mem ((mem_halfCube_iff hh _ _).mpr rfl)]
          simp [e]
        · intro z' _ hne
          rw [Set.indicator_of_notMem (fun hx => hne ((mem_halfCube_iff hh _ _).mp hx).symm)]
        · intro hnot; exact absurd hmem hnot
      · have hsum0 : ∑ z' ∈ Z', (halfCube h z').indicator
            (fun _ => e_cell z' i - sineLp (R_far + (i.1 : ℝ)) 1 0) x' = 0 := by
          refine Finset.sum_eq_zero fun z' hz' => ?_
          rw [Set.indicator_of_notMem]
          intro hx
          exact hmem (((mem_halfCube_iff hh _ _).mp hx).symm ▸ hz')
        rw [hsum0, add_zero]
        simp [e, e_cell, hP_empty _ hmem]
    rw [heq]
    exact stronglyMeasurable_const.add
      (Finset.stronglyMeasurable_sum Z' fun z' _ => stronglyMeasurable_const.indicator (measurableSet_halfCube h z'))
  have hw_nonneg : ∀ i x', 0 ≤ w i x' := by
    intro i x'
    dsimp only [w, w_cell]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hw_le_one : ∀ i x', w i x' ≤ 1 := by
    intro i x'
    dsimp only [w, w_cell]
    split_ifs
    · exact max_le (sub_le_self 1 (sq_nonneg _)) zero_le_one
    · exact zero_le_one
  have hw_supp : ∃ r : ℝ, ∀ i x', r < ‖x'‖ → w i x' = 0 := by
    have hbdd_U : Bornology.IsBounded (⋃ z' ∈ Z', halfCube h z') := by
      refine (Bornology.isBounded_biUnion_finset _).mpr fun z' _ => ?_
      refine (Metric.isBounded_iff_subset_closedBall (0 : E n)).mpr ?_
      let c : E n := WithLp.toLp 2 (fun j => h * (z' j : ℝ))
      refine ⟨‖c‖ + Real.sqrt n * h, fun x' hx' => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hc : c ∈ closedCube h z' := by
        intro j
        change h * (z' j : ℝ) ≤ h * (z' j : ℝ) ∧ h * (z' j : ℝ) ≤ h * ((z' j : ℝ) + 1)
        exact ⟨le_rfl, by linarith⟩
      calc ‖x'‖ = dist x' 0 := (dist_zero_right x').symm
        _ ≤ dist x' c + dist c 0 := dist_triangle x' c 0
        _ ≤ Real.sqrt n * h + ‖c‖ := by
            rw [dist_zero_right]
            linarith [dist_le_of_mem_closedCube hh (halfCube_subset_closedCube h z' hx') hc]
        _ = ‖c‖ + Real.sqrt n * h := add_comm _ _
    obtain ⟨r, hr⟩ := hbdd_U.subset_closedBall (0 : E n)
    refine ⟨r, fun i x' hx' => ?_⟩
    rw [hw_eq_sum]
    refine Finset.sum_eq_zero fun z' hz' => ?_
    rw [Set.indicator_of_notMem]
    intro hmem
    have hball := hr (mem_biUnion hz' hmem)
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    linarith
  have horth : ∀ x', Orthonormal ℂ fun i => e i x' := by
    intro x'
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [e, e_cell]
    set z' := cellIdx h x'
    by_cases hi : i.1 < (P z').card <;> by_cases hj : j.1 < (P z').card
    · simp only [dite_eq_left hi, dite_eq_left hj]
      set p := (eP z' ⟨i.1, hi⟩).1
      set q := (eP z' ⟨j.1, hj⟩).1
      have hp_mem : p.1 ∈ runStarts (J z') := (Finset.mem_product.mp (eP z' ⟨i.1, hi⟩).2).1
      have hq_mem : q.1 ∈ runStarts (J z') := (Finset.mem_product.mp (eP z' ⟨j.1, hj⟩).2).1
      have hlp : 0 < h * (runLen (J z') p.1 : ℝ) :=
        mul_pos hh (Nat.cast_pos.mpr (runLen_pos (Finset.mem_filter.mp hp_mem).1))
      by_cases hpq1 : p.1 = q.1
      · rw [hpq1, inner_sineLp_same (by rwa [← hpq1])]
        have hiff : p.2 = q.2 ↔ i = j := by
          constructor
          · intro hpq2
            have hpq : p = q := Prod.ext hpq1 hpq2
            have hsub : eP z' ⟨i.1, hi⟩ = eP z' ⟨j.1, hj⟩ := Subtype.ext hpq
            have hfin := (eP z').injective hsub
            have hval := congrArg Fin.val hfin
            exact Fin.ext hval
          · intro hij
            subst hij
            rfl
        simp [hiff]
      · have hne_ij : i ≠ j := by
          intro hij; subst hij; exact hpq1 rfl
        have hend_p : h * (p.1 : ℝ) + h * (runLen (J z') p.1 : ℝ) = h * (runEnd (J z') p.1 : ℝ) := by
          simp only [runEnd, Int.cast_add, Int.cast_natCast]; ring
        have hend_q : h * (q.1 : ℝ) + h * (runLen (J z') q.1 : ℝ) = h * (runEnd (J z') q.1 : ℝ) := by
          simp only [runEnd, Int.cast_add, Int.cast_natCast]; ring
        rw [inner_sineLp_disjoint (by rw [hend_p, hend_q]; exact run_disjoint hp_mem hq_mem hpq1 hh)]
        simp [hne_ij]
    · simp only [dite_eq_left hi, dite_eq_right hj]
      have hne_ij : i ≠ j := fun hij => hj (hij ▸ hi)
      set p := (eP z' ⟨i.1, hi⟩).1
      have hp_mem : p.1 ∈ runStarts (J z') := (Finset.mem_product.mp (eP z' ⟨i.1, hi⟩).2).1
      have hdisj : Disjoint (Ioo (h * (p.1 : ℝ)) (h * (p.1 : ℝ) + h * (runLen (J z') p.1 : ℝ)))
          (Ioo (R_far + (j.1 : ℝ)) (R_far + (j.1 : ℝ) + 1)) := by
        rw [Set.disjoint_left]
        intro t ht₁ ht₂
        have hend_p : h * (p.1 : ℝ) + h * (runLen (J z') p.1 : ℝ) = h * (runEnd (J z') p.1 : ℝ) := by
          simp only [runEnd, Int.cast_add, Int.cast_natCast]; ring
        have hle := hR_far z' p.1 hp_mem
        linarith [ht₁.2, ht₂.1, Nat.cast_nonneg (α := ℝ) j.1]
      rw [inner_sineLp_disjoint hdisj]
      simp [hne_ij]
    · simp only [dite_eq_right hi, dite_eq_left hj]
      have hne_ij : i ≠ j := fun hij => hi (hij.symm ▸ hj)
      set q := (eP z' ⟨j.1, hj⟩).1
      have hq_mem : q.1 ∈ runStarts (J z') := (Finset.mem_product.mp (eP z' ⟨j.1, hj⟩).2).1
      have hdisj : Disjoint (Ioo (R_far + (i.1 : ℝ)) (R_far + (i.1 : ℝ) + 1))
          (Ioo (h * (q.1 : ℝ)) (h * (q.1 : ℝ) + h * (runLen (J z') q.1 : ℝ))) := by
        rw [Set.disjoint_left]
        intro t ht₁ ht₂
        have hend_q : h * (q.1 : ℝ) + h * (runLen (J z') q.1 : ℝ) = h * (runEnd (J z') q.1 : ℝ) := by
          simp only [runEnd, Int.cast_add, Int.cast_natCast]; ring
        have hle := hR_far z' q.1 hq_mem
        linarith [ht₁.1, ht₂.2, Nat.cast_nonneg (α := ℝ) i.1]
      rw [inner_sineLp_disjoint hdisj]
      simp [hne_ij]
    · simp only [dite_eq_right hi, dite_eq_right hj]
      by_cases hij : i = j
      · subst hij
        simpa using inner_sineLp_same (a := R_far + (i.1 : ℝ)) zero_lt_one 0 0
      · have hdisj : Disjoint (Ioo (R_far + (i.1 : ℝ)) (R_far + (i.1 : ℝ) + 1))
            (Ioo (R_far + (j.1 : ℝ)) (R_far + (j.1 : ℝ) + 1)) := by
          rw [Set.disjoint_left]
          intro t ht₁ ht₂
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
            linarith [ht₁.2, ht₂.1]
          · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
            linarith [ht₁.1, ht₂.2]
        rw [inner_sineLp_disjoint hdisj]
        simp [hij]
  -- Step 6: Compare schrodingerValue w e k with dirichletEigenvalue Ω k for k < N
  have hschrod_le : ∀ k : Fin N, schrodingerValue w e k.1 ≤ dirichletEigenvalue Ω k.1 + ε - 1 := by
    intro k
    have hV_univ : ∀ u ∈ V k, u ∈ testFunctions (univ : Set (E (n + 1))) := fun u hu =>
      let ⟨h1, h2, _⟩ := hV_sub k hu; ⟨h1, h2, subset_univ _⟩
    let Φ : V k →ₗ[ℂ] (E n → H1) :=
      { toFun := fun u => sliceLp u.1
        map_add' := fun u v => sliceLp_add (hV_univ u.1 u.2) (hV_univ v.1 v.2)
        map_smul' := fun c u => sliceLp_smul c (hV_univ u.1 u.2) }
    have hΦ_inj : Function.Injective Φ := by
      intro u₁ u₂ hEq
      have hsub : Φ (u₁ - u₂) = 0 := by rw [map_sub, hEq, sub_self]
      have hu0 : u₁ - u₂ = 0 := by
        ext1
        by_contra hne
        have hpos : 0 < mass (u₁ - u₂).1 :=
          mass_pos_of_ne_zero (hV_sub k (u₁ - u₂).2).1.continuous (hV_sub k (u₁ - u₂).2).2.1 hne
        have hzero : mass (sliceLp (u₁ - u₂).1) = 0 := by
          change mass (Φ (u₁ - u₂)) = 0
          rw [hsub]
          simp [mass]
        rw [mass_sliceLp (hV_univ (u₁ - u₂).1 (u₁ - u₂).2)] at hzero
        linarith
      exact sub_eq_zero.mp hu0
    let Vtilde : Submodule ℂ (E n → H1) := LinearMap.range Φ
    refine csInf_le (schrodingerValue_bddBelow hw_meas he_meas hw_nonneg hw_le_one horth k.1) ?_
    refine ⟨Vtilde, ?_, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩
      exact sliceLp_mem_vecTestFunctions (hV_univ u.1 u.2)
    · rw [← (LinearEquiv.ofInjective Φ hΦ_inj).finrank_eq, hV_dim k]
    · rintro _ ⟨u, rfl⟩
      have hu_univ := hV_univ u.1 u.2
      have hpt : ∀ x' : E n,
          ‖sliceLp u.1 x'‖ ^ 2 - ∑ i : Fin m, w i x' * ‖inner ℂ (e i x') (sliceLp u.1 x')‖ ^ 2
            ≤ ∫ t : ℝ, ‖pd 0 u.1 (consE t x')‖ ^ 2 := by
        intro x'
        set z' := cellIdx h x'
        have hx'_closed : x' ∈ closedCube h z' :=
          halfCube_subset_closedCube h z' ((mem_halfCube_iff hh z' x').mpr rfl)
        have hsum_eq : ∑ i : Fin m, w i x' * ‖inner ℂ (e i x') (sliceLp u.1 x')‖ ^ 2 =
            ∑ a ∈ runStarts (J z'), ∑ j ∈ Finset.range M,
              max (1 - (Real.pi * ((j : ℝ) + 1) / (h * (runLen (J z') a : ℝ))) ^ 2) 0 *
                ‖∫ t : ℝ, (sineFun (h * (a : ℝ)) (h * (runLen (J z') a : ℝ)) j t : ℂ) * u.1 (consE t x')‖ ^ 2 := by
          let F : ℤ × ℕ → ℝ := fun p =>
            max (1 - (Real.pi * ((p.2 : ℝ) + 1) / (h * (runLen (J z') p.1 : ℝ))) ^ 2) 0 *
              ‖inner ℂ (sineLp (h * (p.1 : ℝ)) (h * (runLen (J z') p.1 : ℝ)) p.2) (sliceLp u.1 x')‖ ^ 2
          have h1 : ∑ i : Fin m, w i x' * ‖inner ℂ (e i x') (sliceLp u.1 x')‖ ^ 2 =
              ∑ i : Fin m, if hi : i.1 < (P z').card then F (eP z' ⟨i.1, hi⟩).1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hwz : w i x' = w_cell z' i := rfl
            have hez : e i x' = e_cell z' i := rfl
            rw [hwz, hez]
            dsimp only [w_cell, e_cell, F]
            by_cases hi : i.1 < (P z').card
            · simp only [dite_eq_left hi]
            · simp only [dite_eq_right hi, zero_mul]
          refine h1.trans ((sum_fin_ite_lt (hP_card_le z') (fun j => F (eP z' j).1)).trans ?_)
          rw [Equiv.sum_comp (eP z') (fun q : P z' => F q.1), Finset.univ_eq_attach]
          rw [Finset.sum_attach (P z') F, Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
          dsimp only [F]
          rw [inner_sineLp_sliceLp hu_univ.1.continuous hu_univ.2.1]
        rw [norm_sliceLp_sq hu_univ.1.continuous hu_univ.2.1, hsum_eq]
        exact slice_interval_bound hh hK_comp hZK hu_univ
          ((hK₁_supp k u.1 u.2).trans subset_union_left) hx'_closed (hJ_iff z') (hM_bound z')
      have hv_tf := sliceLp_mem_vecTestFunctions hu_univ
      have hint_mass : Integrable (fun x' : E n => ‖sliceLp u.1 x'‖ ^ 2) :=
        (hv_tf.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
          ((hv_tf.2.comp_left norm_zero).comp_left (zero_pow two_ne_zero))
      have hint_pot := integrable_potential_term hw_meas he_meas hw_nonneg hw_le_one horth hv_tf
      have hpd0 := (pd_mem_testFunctions_univ hu_univ 0).1
      have hint_pd0 : Integrable (fun x' : E n => ∫ t : ℝ, ‖pd 0 u.1 (consE t x')‖ ^ 2) :=
        (integral_consE ((hpd0.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
          ((hpd0.2.1.comp_left norm_zero).comp_left (zero_pow two_ne_zero)))).1
      have hint_ineq : mass (sliceLp u.1) - ∫ x' : E n, ∑ i : Fin m, w i x' * ‖inner ℂ (e i x') (sliceLp u.1 x')‖ ^ 2
          ≤ ∫ x' : E n, ∫ t : ℝ, ‖pd 0 u.1 (consE t x')‖ ^ 2 := by
        unfold mass
        rw [← integral_sub hint_mass hint_pot]
        exact integral_mono (hint_mass.sub hint_pot) hint_pd0 hpt
      have henergy_eq := energy_sliceLp hu_univ
      have hmass_eq := mass_sliceLp hu_univ
      have hVb := hV_bound k u.1 u.2
      change energy (sliceLp u.1) - ∫ x' : E n, ∑ i : Fin m, w i x' * ‖inner ℂ (e i x') (sliceLp u.1 x')‖ ^ 2
        ≤ (dirichletEigenvalue Ω k.1 + ε - 1) * mass (sliceLp u.1)
      rw [hmass_eq]
      rw [hmass_eq] at hint_ineq
      have hexp : (dirichletEigenvalue Ω k.1 + ε - 1) * mass u.1 =
          (dirichletEigenvalue Ω k.1 + ε) * mass u.1 - mass u.1 := by ring
      rw [hexp]
      linarith
  -- Step 7: Apply LaptevWeidl
  have hsep : TopologicalSpace.SeparableSpace H1 := separable_H1
  have hnon : Nontrivial H1 := nontrivial_H1
  obtain ⟨hLW_summ, hLW_ineq⟩ := hLW H1 m w e hw_meas he_meas hw_nonneg ⟨1, hw_le_one⟩ hw_supp horth
  have hsum_le_tsum : ∑ k ∈ Finset.range N, (max (1 - ε - dirichletEigenvalue Ω k) 0) ^ γ
      ≤ weylConst γ n * ∫ x' : E n, ∑ i : Fin m, w i x' ^ (γ + (n : ℝ) / 2) := by
    calc ∑ k ∈ Finset.range N, (max (1 - ε - dirichletEigenvalue Ω k) 0) ^ γ
        ≤ ∑ k ∈ Finset.range N, (max (-schrodingerValue w e k) 0) ^ γ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hle := hschrod_le ⟨k, Finset.mem_range.mp hk⟩
          exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 (by linarith)) hγ_pos.le
      _ ≤ ∑' k : ℕ, (max (-schrodingerValue w e k) 0) ^ γ :=
          hLW_summ.sum_le_tsum (Finset.range N) fun k _ => Real.rpow_nonneg (le_max_right _ _) _
      _ ≤ weylConst γ n * ∫ x' : E n, ∑ i : Fin m, w i x' ^ (γ + (n : ℝ) / 2) := hLW_ineq
  -- Step 8: Evaluate the RHS integral via intervalDeficit, weylConst_dim_one, weylConst_factor
  have hrhs_int : ∫ x' : E n, ∑ i : Fin m, w i x' ^ (γ + (n : ℝ) / 2) =
      ∑ z' ∈ Z', h ^ n * ∑ a ∈ runStarts (J z'),
        (weylConst (γ + (n : ℝ) / 2) 1 * (h * (runLen (J z') a : ℝ)) -
          intervalDeficit (γ + (n : ℝ) / 2) (h * (runLen (J z') a : ℝ))) := by
    have hpt : ∀ x' : E n, ∑ i : Fin m, w i x' ^ (γ + (n : ℝ) / 2) =
        ∑ z' ∈ Z', (halfCube h z').indicator
          (fun _ => ∑ i : Fin m, w_cell z' i ^ (γ + (n : ℝ) / 2)) x' := by
      intro x'
      by_cases hmem : cellIdx h x' ∈ Z'
      · rw [Finset.sum_eq_single (cellIdx h x')]
        · rw [Set.indicator_of_mem ((mem_halfCube_iff hh _ _).mpr rfl)]
        · intro z' _ hne
          rw [Set.indicator_of_notMem (fun hx => hne ((mem_halfCube_iff hh _ _).mp hx).symm)]
        · intro hnot; exact absurd hmem hnot
      · have h0 : ∀ i : Fin m, w i x' ^ (γ + (n : ℝ) / 2) = 0 := by
          intro i
          have : w i x' = 0 := by simp [w, w_cell, hP_empty _ hmem]
          rw [this, Real.zero_rpow hβ_pos.ne']
        simp only [h0, Finset.sum_const_zero]
        symm
        refine Finset.sum_eq_zero fun z' hz' => ?_
        rw [Set.indicator_of_notMem]
        intro hx
        exact hmem (((mem_halfCube_iff hh _ _).mp hx).symm ▸ hz')
    simp_rw [hpt]
    rw [integral_finsetSum _ fun z' _ => by
      rw [integrable_indicator_iff (measurableSet_halfCube h z')]
      have hfin : volume (halfCube h z') < ⊤ := by
        rw [volume_halfCube hh z']
        exact ENNReal.ofReal_lt_top
      have : IsFiniteMeasure (volume.restrict (halfCube h z')) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
      exact integrable_const _]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [integral_indicator_const _ (measurableSet_halfCube h z'), smul_eq_mul, volume_real_halfCube hh z']
    congr 1
    let G : ℤ × ℕ → ℝ := fun p =>
      (max (1 - (Real.pi * ((p.2 : ℝ) + 1) / (h * (runLen (J z') p.1 : ℝ))) ^ 2) 0) ^ (γ + (n : ℝ) / 2)
    have h1 : ∑ i : Fin m, w_cell z' i ^ (γ + (n : ℝ) / 2) =
        ∑ i : Fin m, if hi : i.1 < (P z').card then G (eP z' ⟨i.1, hi⟩).1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [w_cell, G]
      by_cases hi : i.1 < (P z').card
      · simp [hi]
      · simp [hi, Real.zero_rpow hβ_pos.ne']
    refine h1.trans ((sum_fin_ite_lt (hP_card_le z') (fun j => G (eP z' j).1)).trans ?_)
    rw [Equiv.sum_comp (eP z') (fun q : P z' => G q.1),
      Finset.univ_eq_attach, Finset.sum_attach (P z') G, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    dsimp only [G]
    set l : ℝ := h * (runLen (J z') a : ℝ)
    have hl : 0 < l := mul_pos hh (Nat.cast_pos.mpr (runLen_pos (Finset.mem_filter.mp ha).1))
    have htsum : ∑ k ∈ Finset.range M, (max (1 - (Real.pi * ((k : ℝ) + 1) / l) ^ 2) 0) ^ (γ + (n : ℝ) / 2) =
        ∑' k : ℕ, (max (1 - (Real.pi * ((k : ℝ) + 1) / l) ^ 2) 0) ^ (γ + (n : ℝ) / 2) := by
      symm
      refine tsum_eq_sum fun k hk => ?_
      have hkM : M ≤ k := by simpa [Finset.mem_range] using hk
      have hge1 : 1 ≤ Real.pi * ((k : ℝ) + 1) / l := by
        rw [one_le_div hl]
        calc l ≤ Real.pi * ((M : ℝ) + 1) := hM_bound z' a ha
          _ ≤ Real.pi * ((k : ℝ) + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
              have : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkM
              linarith
      have hle0 : 1 - (Real.pi * ((k : ℝ) + 1) / l) ^ 2 ≤ 0 := by nlinarith
      rw [max_eq_right hle0, Real.zero_rpow hβ_pos.ne']
    rw [htsum]
    unfold intervalDeficit
    rw [weylConst_dim_one hβ_pos]
    ring
  -- Step 9: Bound the volume term and the deficit term
  have hvol_term : ∑ z' ∈ Z', h ^ n * ∑ a ∈ runStarts (J z'), (h * (runLen (J z') a : ℝ))
      ≤ volume.real Ω := by
    have heq : ∑ z' ∈ Z', h ^ n * ∑ a ∈ runStarts (J z'), (h * (runLen (J z') a : ℝ)) =
        (Z.card : ℝ) * h ^ (n + 1) := by
      have hinner : ∀ z' ∈ Z', h ^ n * ∑ a ∈ runStarts (J z'), (h * (runLen (J z') a : ℝ)) =
          ((J z').card : ℝ) * h ^ (n + 1) := by
        intro z' _
        rw [← Finset.mul_sum, ← Nat.cast_sum, sum_runLen_eq_card]
        ring
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Nat.cast_sum, hsum_J_card]
    rw [heq]
    exact card_mul_pow_le_volume hh hΩvol Z (fun z hz => (hZ_iff z).mp hz)
  classical
  let Z'T : Finset (Fin n → ℤ) := Z'.filter (fun z' => (halfCube h z' ∩ T').Nonempty)
  have hdef_term : (volume.real T - ε) * m₀ ≤
      ∑ z' ∈ Z', h ^ n * ∑ a ∈ runStarts (J z'), intervalDeficit (γ + (n : ℝ) / 2) (h * (runLen (J z') a : ℝ)) := by
    have hT'_sub_U : T' ⊆ ⋃ z' ∈ Z'T, halfCube h z' := by
      intro x' hx'
      set z' := cellIdx h x'
      have hx'_hc : x' ∈ halfCube h z' := (mem_halfCube_iff hh z' x').mpr rfl
      set j₀ : ℤ := ⌊α / h⌋
      have hj₀_le : h * (j₀ : ℝ) ≤ α := by
        have := (le_div_iff₀ hh).mp (Int.floor_le (α / h)); linarith
      have hj₀_lt : α < h * ((j₀ : ℝ) + 1) := by
        have := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (α / h)); linarith
      have hcons_cube : consE α x' ∈ closedCube h (Fin.cons j₀ z') := by
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa [consE] using And.intro hj₀_le hj₀_lt.le
        · intro k; simpa [consE] using halfCube_subset_closedCube h z' hx'_hc k
      have hcons_K : consE α x' ∈ K :=
        Or.inr ⟨(α, x'), ⟨⟨le_rfl, hα.le⟩, hx'⟩, rfl⟩
      have hcons_Z : Fin.cons j₀ z' ∈ Z := hZK _ ⟨consE α x', hcons_cube, hcons_K⟩
      have hz'_Z' : z' ∈ Z' := Finset.mem_image.mpr ⟨Fin.cons j₀ z', hcons_Z, by simp⟩
      have hz'_Z'T : z' ∈ Z'T := Finset.mem_filter.mpr ⟨hz'_Z', ⟨x', hx'_hc, hx'⟩⟩
      exact mem_biUnion hz'_Z'T hx'_hc
    have hT'_le_card : volume.real T' ≤ (Z'T.card : ℝ) * h ^ n := by
      have hdisj : (Z'T : Set (Fin n → ℤ)).PairwiseDisjoint (halfCube h) :=
        fun z₁ _ z₂ _ hne => pairwiseDisjoint_halfCube hh hne
      have hU_vol : volume (⋃ z' ∈ Z'T, halfCube h z') = ENNReal.ofReal ((Z'T.card : ℝ) * h ^ n) := by
        rw [measure_biUnion_finset hdisj fun z' _ => measurableSet_halfCube h z']
        simp only [volume_halfCube hh, Finset.sum_const, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hle := ENNReal.toReal_mono (hU_vol ▸ ENNReal.ofReal_ne_top) (measure_mono hT'_sub_U)
      rwa [hU_vol, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh.le _))] at hle
    have hcell_def : ∀ z' ∈ Z'T, m₀ ≤ ∑ a ∈ runStarts (J z'),
        intervalDeficit (γ + (n : ℝ) / 2) (h * (runLen (J z') a : ℝ)) := by
      intro z' hz'
      obtain ⟨x', hx'_hc, hx'_T'⟩ := (Finset.mem_filter.mp hz').2
      set j₁ : ℤ := ⌊α / h⌋
      set j₂ : ℤ := ⌊α' / h⌋
      have hj12 : j₁ ≤ j₂ := Int.floor_mono (div_le_div_of_nonneg_right hα.le hh.le)
      have hcov : ∀ j : ℤ, j₁ ≤ j → j ≤ j₂ → j ∈ J z' := by
        intro j h1 h2
        rw [hJ_iff]
        set t : ℝ := max α (h * (j : ℝ))
        have ht_ge_α : α ≤ t := le_max_left _ _
        have ht_le_α' : t ≤ α' := by
          refine max_le hα.le ?_
          have h2r : (j : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast h2
          have hfl : (j₂ : ℝ) ≤ α' / h := Int.floor_le (α' / h)
          have := (le_div_iff₀ hh).mp (h2r.trans hfl)
          linarith
        have ht_ge_hj : h * (j : ℝ) ≤ t := le_max_right _ _
        have ht_le_hj1 : t ≤ h * ((j : ℝ) + 1) := by
          refine max_le ?_ (by linarith)
          have h1r : (j₁ : ℝ) ≤ (j : ℝ) := by exact_mod_cast h1
          have hfl : α / h < (j₁ : ℝ) + 1 := Int.lt_floor_add_one (α / h)
          have hjj : (j₁ : ℝ) + 1 ≤ (j : ℝ) + 1 := by linarith
          have := (div_lt_iff₀ hh).mp (hfl.trans_le hjj)
          linarith
        have hcube : consE t x' ∈ closedCube h (Fin.cons j z') := by
          intro i
          refine Fin.cases ?_ ?_ i
          · simpa [consE] using And.intro ht_ge_hj ht_le_hj1
          · intro k; simpa [consE] using halfCube_subset_closedCube h z' hx'_hc k
        exact hZK _ ⟨consE t x', hcube, Or.inr ⟨(t, x'), ⟨⟨ht_ge_α, ht_le_α'⟩, hx'_T'⟩, rfl⟩⟩
      obtain ⟨a₀, ha₀, ha₀_le, ha₀_end⟩ := exists_run_covering hj12 hcov
      set l₀ : ℝ := h * (runLen (J z') a₀ : ℝ)
      have hl₀_pos : 0 < l₀ := mul_pos hh (Nat.cast_pos.mpr (runLen_pos (Finset.mem_filter.mp ha₀).1))
      have hl₀_ge : α' - α - 1 ≤ l₀ := by
        have hfl1 : h * (j₁ : ℝ) ≤ α := by
          have := (le_div_iff₀ hh).mp (Int.floor_le (α / h)); linarith
        have hfl2 : α' < h * ((j₂ : ℝ) + 1) := by
          have := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (α' / h)); linarith
        have hlen_ge : (j₂ : ℝ) + 1 - (j₁ : ℝ) ≤ (runLen (J z') a₀ : ℝ) := by
          have : j₂ + 1 - j₁ ≤ (runLen (J z') a₀ : ℤ) := by unfold runEnd at ha₀_end; omega
          exact_mod_cast this
        have hmul_ge : h * ((j₂ : ℝ) + 1 - (j₁ : ℝ)) ≤ l₀ :=
          mul_le_mul_of_nonneg_left hlen_ge hh.le
        linarith
      calc m₀ ≤ intervalDeficit (γ + (n : ℝ) / 2) l₀ := hm l₀ hl₀_ge hl₀_pos
        _ ≤ ∑ a ∈ runStarts (J z'),
            intervalDeficit (γ + (n : ℝ) / 2) (h * (runLen (J z') a : ℝ)) :=
          Finset.single_le_sum (fun a ha => intervalDeficit_nonneg hβ_ge
            (mul_pos hh (Nat.cast_pos.mpr (runLen_pos (Finset.mem_filter.mp ha).1)))) ha₀
    calc (volume.real T - ε) * m₀
        ≤ volume.real T' * m₀ := mul_le_mul_of_nonneg_right hT'_vol hm₀
      _ ≤ ((Z'T.card : ℝ) * h ^ n) * m₀ := mul_le_mul_of_nonneg_right hT'_le_card hm₀
      _ = ∑ _z' ∈ Z'T, h ^ n * m₀ := by simp [mul_assoc, mul_comm]
      _ ≤ ∑ z' ∈ Z'T, h ^ n * ∑ a ∈ runStarts (J z'),
            intervalDeficit (γ + (n : ℝ) / 2) (h * (runLen (J z') a : ℝ)) :=
          Finset.sum_le_sum fun z' hz' => mul_le_mul_of_nonneg_left (hcell_def z' hz') (pow_nonneg hh.le n)
      _ ≤ ∑ z' ∈ Z', h ^ n * ∑ a ∈ runStarts (J z'),
            intervalDeficit (γ + (n : ℝ) / 2) (h * (runLen (J z') a : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z' _ _ =>
            mul_nonneg (pow_nonneg hh.le n) (Finset.sum_nonneg fun a ha =>
              intervalDeficit_nonneg hβ_ge (mul_pos hh (Nat.cast_pos.mpr (runLen_pos (Finset.mem_filter.mp ha).1))))
  -- Step 10: Combine everything
  have hsplit : weylConst γ n * ∫ x' : E n, ∑ i : Fin m, w i x' ^ (γ + (n : ℝ) / 2) =
      weylConst γ (n + 1) * (∑ z' ∈ Z', h ^ n * ∑ a ∈ runStarts (J z'), (h * (runLen (J z') a : ℝ))) -
      weylConst γ n * (∑ z' ∈ Z', h ^ n * ∑ a ∈ runStarts (J z'),
        intervalDeficit (γ + (n : ℝ) / 2) (h * (runLen (J z') a : ℝ))) := by
    rw [hrhs_int, weylConst_factor hγ_pos n]
    have hsub : ∀ z' ∈ Z', h ^ n * ∑ a ∈ runStarts (J z'),
        (weylConst (γ + (n : ℝ) / 2) 1 * (h * (runLen (J z') a : ℝ)) -
          intervalDeficit (γ + (n : ℝ) / 2) (h * (runLen (J z') a : ℝ))) =
        weylConst (γ + (n : ℝ) / 2) 1 * (h ^ n * ∑ a ∈ runStarts (J z'), (h * (runLen (J z') a : ℝ))) -
        h ^ n * ∑ a ∈ runStarts (J z'), intervalDeficit (γ + (n : ℝ) / 2) (h * (runLen (J z') a : ℝ)) := by
      intro z' _
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  calc ∑ k ∈ Finset.range N, (max (1 - ε - dirichletEigenvalue Ω k) 0) ^ γ
      ≤ weylConst γ n * ∫ x' : E n, ∑ i : Fin m, w i x' ^ (γ + (n : ℝ) / 2) := hsum_le_tsum
    _ = weylConst γ (n + 1) * (∑ z' ∈ Z', h ^ n * ∑ a ∈ runStarts (J z'), (h * (runLen (J z') a : ℝ))) -
        weylConst γ n * (∑ z' ∈ Z', h ^ n * ∑ a ∈ runStarts (J z'),
          intervalDeficit (γ + (n : ℝ) / 2) (h * (runLen (J z') a : ℝ))) := hsplit
    _ ≤ weylConst γ (n + 1) * volume.real Ω - weylConst γ n * ((volume.real T - ε) * m₀) :=
        sub_le_sub (mul_le_mul_of_nonneg_left hvol_term (weylConst_nonneg γ (n + 1)))
          (mul_le_mul_of_nonneg_left hdef_term (weylConst_nonneg γ n))
    _ = weylConst γ (n + 1) * volume.real Ω - weylConst γ n * (volume.real T - ε) * m₀ := by ring

/-- If all sections of `Ω` over the set `T` contain the interval `[α, α']`, then the excess of `Ω` is at least
`L_{γ,n} |T|` times the smallest deficit of the intervals that are at least as long. -/
theorem excess_ge_slices {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 3 / 2 ≤ γ) (hLW : LaptevWeidl γ n) {Ω : Set (E (n + 1))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {T : Set (E n)} (hT : IsOpen T) {α α' : ℝ} (hα : α < α')
    (hsec : ∀ x' ∈ T, ∀ t ∈ Icc α α', consE t x' ∈ Ω) {m₀ : ℝ}
    (hm : ∀ l : ℝ, α' - α - 1 ≤ l → 0 < l → m₀ ≤ intervalDeficit (γ + n / 2) l) :
    weylConst γ n * volume.real T * m₀ ≤ excess γ Ω := by
  have hΩvol : volume Ω ≠ ⊤ := hbdd.measure_lt_top.ne
  have hex_nn : 0 ≤ excess γ Ω := excess_nonneg (by omega) (by linarith) hΩ hΩvol
  by_cases hTne : T.Nonempty
  · by_cases hm₀ : 0 ≤ m₀
    · have hTbdd : Bornology.IsBounded T := by
        obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E (n + 1))
        refine (Metric.isBounded_iff_subset_closedBall (0 : E n)).mpr ⟨R, fun x' hx' => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hmem := hR (hsec x' hx' α ⟨le_rfl, hα.le⟩)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact (norm_le_norm_consE α x').trans hmem
      have hTvol : volume T ≠ ⊤ := hTbdd.measure_lt_top.ne
      have hΩne : Ω.Nonempty := by
        obtain ⟨x', hx'⟩ := hTne
        exact ⟨consE α x', hsec x' hx' α ⟨le_rfl, hα.le⟩⟩
      obtain ⟨N, hN⟩ := eigenvalue_large (by omega) hΩ hΩne hΩvol 1
      have hγ_pos : 0 < γ := by linarith
      have hriesz : rieszMean γ Ω 1 = ∑ k ∈ Finset.range N, (max (1 - dirichletEigenvalue Ω k) 0) ^ γ := by
        simp only [rieszMean_eq_tsum]
        refine tsum_eq_sum fun k hk => ?_
        have hge : 1 ≤ dirichletEigenvalue Ω k := hN k (by simpa [Finset.mem_range] using hk)
        rw [max_eq_right (by linarith), Real.zero_rpow hγ_pos.ne']
      let f : ℝ → ℝ := fun ε => ∑ k ∈ Finset.range N, (max (1 - ε - dirichletEigenvalue Ω k) 0) ^ γ
      let g : ℝ → ℝ := fun ε => weylConst γ (n + 1) * volume.real Ω - weylConst γ n * (volume.real T - ε) * m₀
      have hf_cont : Continuous f :=
        continuous_finsetSum _ fun k _ =>
          (((continuous_const.sub continuous_id).sub continuous_const).max continuous_const).rpow_const
            (fun _ => Or.inr hγ_pos.le)
      have hg_cont : Continuous g :=
        continuous_const.sub ((continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const)
      have hfg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≤ g ε :=
        eventually_nhdsWithin_of_forall fun ε hε =>
          finite_sum_bound hn hγ hLW hΩ hbdd hT hTne hTvol hα hsec hm₀ hm N hε
      have h0 : f 0 ≤ g 0 :=
        le_of_tendsto_of_tendsto
          (hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hfg
      have hf0 : f 0 = rieszMean γ Ω 1 := by simp [f, hriesz]
      have hg0 : g 0 = weylConst γ (n + 1) * volume.real Ω - weylConst γ n * volume.real T * m₀ := by
        simp [g]
      rw [hf0, hg0] at h0
      unfold excess
      linarith
    · push Not at hm₀
      have hle0 : weylConst γ n * volume.real T * m₀ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (weylConst_nonneg γ n) ENNReal.toReal_nonneg) hm₀.le
      exact hle0.trans hex_nn
  · rw [Set.not_nonempty_iff_eq_empty] at hTne
    subst hTne
    simpa [Measure.real] using hex_nn

end OptimalBalls

end
