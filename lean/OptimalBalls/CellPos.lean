-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Recovery
public import OptimalBalls.VLower

/-! # The surface constant is positive: Lemma 3.2 of the paper -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

theorem faceLayer_box (hd : 1 ≤ d) : ∃ (m : ℕ) (ν : Fin m → E d) (a : Fin m → ℝ),
    (∀ k, ‖ν k‖ = 1) ∧ Function.Injective ν ∧ (∀ k, 0 < a k) ∧ Bornology.IsBounded (poly ν a) := by
  have hsingle_self (i : Fin d) : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by
    simp
  have hsingle_ne {i j : Fin d} (h : j ≠ i) : (EuclideanSpace.single i (1 : ℝ)) j = 0 := by
    simp [h]
  have hsingle_norm (i : Fin d) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin d, ‖(EuclideanSpace.single i (1 : ℝ)) j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, Real.sqrt_one]
  have hinner (x : E d) (i : Fin d) : inner ℝ x (EuclideanSpace.single i (1 : ℝ)) = x i := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  let ν : Fin (d + d) → E d := fun k =>
    if h : k.1 < d then EuclideanSpace.single (⟨k.1, h⟩ : Fin d) (1 : ℝ)
    else -EuclideanSpace.single (⟨k.1 - d, by omega⟩ : Fin d) (1 : ℝ)
  have hν_pos (i : Fin d) : ν ⟨i.1, by omega⟩ = EuclideanSpace.single i (1 : ℝ) := by
    simp [ν, i.2]
  have hν_neg (i : Fin d) : ν ⟨i.1 + d, by omega⟩ = -EuclideanSpace.single i (1 : ℝ) := by
    have h1 : ¬ (i.1 + d < d) := by omega
    have h2 : (⟨i.1 + d - d, by omega⟩ : Fin d) = i := Fin.ext (Nat.add_sub_cancel i.1 d)
    simp [ν, h1, h2]
  refine ⟨d + d, ν, fun _ => 1, ?_, ?_, fun _ => zero_lt_one, ?_⟩
  · intro k
    dsimp only [ν]
    split_ifs
    · exact hsingle_norm _
    · rw [norm_neg]
      exact hsingle_norm _
  · intro k l hkl
    by_cases hk : k.1 < d <;> by_cases hl : l.1 < d
    · let i : Fin d := ⟨k.1, hk⟩
      let j : Fin d := ⟨l.1, hl⟩
      have hkl' : EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.single j (1 : ℝ) := by
        simpa [ν, hk, hl, i, j] using hkl
      have hv := congr_arg (fun v : E d => inner ℝ v (EuclideanSpace.single i (1 : ℝ))) hkl'
      simp only [hinner, hsingle_self] at hv
      by_contra hne
      have hne' : i ≠ j := by
        intro h
        have hval : i.1 = j.1 := congrArg (fun x : Fin d => x.1) h
        exact hne (Fin.ext hval)
      rw [hsingle_ne hne'] at hv
      norm_num at hv
    · let i : Fin d := ⟨k.1, hk⟩
      let j : Fin d := ⟨l.1 - d, by omega⟩
      have hkl' : EuclideanSpace.single i (1 : ℝ) = -EuclideanSpace.single j (1 : ℝ) := by
        simpa [ν, hk, hl, i, j] using hkl
      have hv := congr_arg (fun v : E d => inner ℝ v (EuclideanSpace.single i (1 : ℝ))) hkl'
      rw [inner_neg_left, hinner, hinner, hsingle_self] at hv
      by_cases heq : i = j
      · rw [heq, hsingle_self] at hv
        norm_num at hv
      · rw [hsingle_ne heq] at hv
        norm_num at hv
    · let i : Fin d := ⟨k.1 - d, by omega⟩
      let j : Fin d := ⟨l.1, hl⟩
      have hkl' : -EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.single j (1 : ℝ) := by
        simpa [ν, hk, hl, i, j] using hkl
      have hv := congr_arg (fun v : E d => inner ℝ v (EuclideanSpace.single j (1 : ℝ))) hkl'
      rw [inner_neg_left, hinner, hinner, hsingle_self] at hv
      by_cases heq : j = i
      · rw [heq, hsingle_self] at hv
        norm_num at hv
      · rw [hsingle_ne heq] at hv
        norm_num at hv
    · let i : Fin d := ⟨k.1 - d, by omega⟩
      let j : Fin d := ⟨l.1 - d, by omega⟩
      have hkl' : EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.single j (1 : ℝ) :=
        neg_inj.mp (by simpa [ν, hk, hl, i, j] using hkl)
      have hv := congr_arg (fun v : E d => inner ℝ v (EuclideanSpace.single i (1 : ℝ))) hkl'
      simp only [hinner, hsingle_self] at hv
      by_contra hne
      have hne' : i ≠ j := by
        intro h
        have hval : k.1 - d = l.1 - d := congr_arg Fin.val h
        exact hne (Fin.ext (by omega))
      rw [hsingle_ne hne'] at hv
      norm_num at hv
  · have hsub : poly ν (fun _ => 1) ⊆ Metric.closedBall (0 : E d) √(d : ℝ) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      calc ∑ i : Fin d, ‖x i‖ ^ 2
          ≤ ∑ _i : Fin d, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            have hpos : x i < 1 := by
              have := hx ⟨i.1, by omega⟩
              rwa [hν_pos i, hinner] at this
            have hneg : -1 < x i := by
              have := hx ⟨i.1 + d, by omega⟩
              rw [hν_neg i, inner_neg_right, hinner] at this
              linarith
            have habs : ‖x i‖ ≤ 1 := by
              rw [Real.norm_eq_abs]
              exact (abs_lt.mpr ⟨hneg, hpos⟩).le
            nlinarith [norm_nonneg (x i)]
        _ = (d : ℝ) := by simp
    exact Metric.isBounded_closedBall.subset hsub

/-- The sum of the volumes of the layers at the faces. -/
theorem sum_faceLayer_le {m : ℕ} {ν : Fin m → E d} {a : Fin m → ℝ} (hν : ∀ k, ‖ν k‖ = 1)
    (hbdd : Bornology.IsBounded (poly ν a)) {R : ℝ} (hR : 0 < R) :
    ∑ k, volume.real (faceLayer ν a R k) ≤
      volume.real (dilate R (poly ν a) \ {x | ∀ k, inner ℝ x (ν k) < R * a k - 1}) := by
  set T : Set (E d) := dilate R (poly ν a) \ {x | ∀ k, inner ℝ x (ν k) < R * a k - 1}
  have hvol_dil : volume (dilate R (poly ν a)) ≠ ⊤ := by
    rw [volume_dilate hR]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbdd.measure_lt_top.ne
  have hT_fin : volume T ≠ ⊤ := ne_top_of_le_ne_top hvol_dil (measure_mono diff_subset)
  have hsub : ∀ k : Fin m, faceLayer ν a R k ⊆ T := by
    intro k x hx
    refine ⟨?_, ?_⟩
    · intro l
      have hlt : inner ℝ x (ν l) < R * a l := by
        by_cases hlk : l = k
        · subst hlk
          exact hx.2.1
        · linarith [hx.2.2 l hlk]
      calc inner ℝ (R⁻¹ • x) (ν l)
          = R⁻¹ * inner ℝ x (ν l) := by rw [real_inner_smul_left]
        _ < R⁻¹ * (R * a l) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hR)
        _ = a l := inv_mul_cancel_left₀ hR.ne' (a l)
    · intro hforall
      linarith [hx.1, hforall k]
  have hfin : ∀ k : Fin m, volume (faceLayer ν a R k) ≠ ⊤ :=
    fun k => ne_top_of_le_ne_top hT_fin (measure_mono (hsub k))
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) (faceLayer ν a R) := by
    intro k _ l _ hkl
    rw [Function.onFun, Set.disjoint_left]
    intro x hxk hxl
    linarith [hxk.1, hxl.2.2 k hkl]
  have hmeas : ∀ k : Fin m, MeasurableSet (faceLayer ν a R k) := by
    intro k
    have hcont (l : Fin m) : Continuous (fun x : E d => inner ℝ x (ν l)) :=
      continuous_id.inner continuous_const
    have h1 : MeasurableSet {x : E d | R * a k - 1 < inner ℝ x (ν k)} :=
      (isOpen_lt continuous_const (hcont k)).measurableSet
    have h2 : MeasurableSet {x : E d | inner ℝ x (ν k) < R * a k} :=
      (isOpen_lt (hcont k) continuous_const).measurableSet
    have h3 : MeasurableSet {x : E d | ∀ l, l ≠ k → inner ℝ x (ν l) < R * a l - 1} := by
      have : {x : E d | ∀ l, l ≠ k → inner ℝ x (ν l) < R * a l - 1} =
          ⋂ l : Fin m, ⋂ (_ : l ≠ k), {x : E d | inner ℝ x (ν l) < R * a l - 1} := by
        ext x
        simp
      rw [this]
      exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
        (isOpen_lt (hcont l) continuous_const).measurableSet
    exact h1.inter (h2.inter h3)
  calc ∑ k : Fin m, volume.real (faceLayer ν a R k)
      = (∑ k : Fin m, volume (faceLayer ν a R k)).toReal := by
        rw [ENNReal.toReal_sum (fun k _ => hfin k)]
        rfl
    _ = (volume (⋃ k ∈ (Finset.univ : Finset (Fin m)), faceLayer ν a R k)).toReal := by
        rw [measure_biUnion_finset hdisj (fun k _ => hmeas k)]
    _ ≤ volume.real T :=
        ENNReal.toReal_mono hT_fin (measure_mono (iUnion₂_subset fun k _ => hsub k))

/-- There is a lower bound for the energy per area of all cells. -/
theorem cell_energy_lower [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ c : Cell d, s₀ ≤ c.cellEnergy γ / (2 * c.S) ^ (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨m, ν, a, hν, hinj, ha, hbdd⟩ := faceLayer_box (d := d) hd1
  set P : Set (E d) := poly ν a
  have hP_open : IsOpen P := by
    have : P = ⋂ k : Fin m, {x : E d | inner ℝ x (ν k) < a k} := by
      ext x
      simp [P, poly]
    rw [this]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have h0P : (0 : E d) ∈ P := by
    intro k
    rw [inner_zero_left]
    exact ha k
  have hP_ne_top : volume P ≠ ⊤ := hbdd.measure_lt_top.ne
  set v : ℝ := volume.real P
  have hv_pos : 0 < v :=
    ENNReal.toReal_pos (hP_open.measure_pos volume ⟨0, h0P⟩).ne' hP_ne_top
  obtain ⟨c1, hc1, h_exc⟩ := excess_ge_vExc (d := d) hd1 hγ
  obtain ⟨c2, hc2, h_vexc⟩ := vExc_lower (d := d) hd1
  obtain ⟨ρ', hρ'⟩ := hbdd.subset_closedBall (0 : E d)
  set ρ₀ : ℝ := max ρ' 1
  have hρ₀_ge : 1 ≤ ρ₀ := le_max_right _ _
  have hρ₀_pos : 0 < ρ₀ := by linarith
  have hP_norm : ∀ x ∈ P, ‖x‖ ≤ ρ₀ := fun x hx => by
    have h1 : dist x (0 : E d) ≤ ρ' := Metric.mem_closedBall.mp (hρ' hx)
    rw [dist_zero_right] at h1
    exact h1.trans (le_max_left _ _)
  choose Ck hCk_pos hCk using fun k : Fin m => one_slab hd (hν k) 1
  set CP : ℝ := (∑ k : Fin m, Ck k * ρ₀ ^ (d - 1)) + 1
  have hCP_pos : 0 < CP := by
    have hsum_nn : 0 ≤ ∑ k : Fin m, Ck k * ρ₀ ^ (d - 1) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hCk_pos k).le (pow_nonneg hρ₀_pos.le _)
    dsimp only [CP]
    linarith
  have hCP : ∀ R : ℝ, 1 ≤ R → ∑ k : Fin m, volume.real (faceLayer ν a R k) ≤ CP * R ^ (d - 1) := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    have hRρ_ge : 1 ≤ R * ρ₀ := by nlinarith
    have hterm : ∀ k : Fin m,
        volume.real (faceLayer ν a R k) ≤ Ck k * ρ₀ ^ (d - 1) * R ^ (d - 1) := by
      intro k
      set S := {x : E d | ‖x‖ ≤ R * ρ₀ ∧ |inner ℝ x (ν k) - R * a k| ≤ 1}
      have hS_fin : volume S ≠ ⊤ := by
        have hS_sub : S ⊆ Metric.closedBall (0 : E d) (R * ρ₀) := fun x hx =>
          Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.1)
        exact ne_top_of_le_ne_top Metric.isBounded_closedBall.measure_lt_top.ne (measure_mono hS_sub)
      have hfl_sub : faceLayer ν a R k ⊆ S := by
        intro x hx
        refine ⟨?_, abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2.1]⟩⟩
        have hx_dil : R⁻¹ • x ∈ P := by
          intro l
          have hlt : inner ℝ x (ν l) < R * a l := by
            by_cases hlk : l = k
            · subst hlk
              exact hx.2.1
            · linarith [hx.2.2 l hlk]
          calc inner ℝ (R⁻¹ • x) (ν l)
              = R⁻¹ * inner ℝ x (ν l) := by rw [real_inner_smul_left]
            _ < R⁻¹ * (R * a l) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hR_pos)
            _ = a l := inv_mul_cancel_left₀ hR_pos.ne' (a l)
        have hnorm_inv : R⁻¹ * ‖x‖ ≤ ρ₀ := by
          have hni := hP_norm (R⁻¹ • x) hx_dil
          rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)] at hni
        calc ‖x‖ = R * (R⁻¹ * ‖x‖) := (mul_inv_cancel_left₀ hR_pos.ne' ‖x‖).symm
          _ ≤ R * ρ₀ := mul_le_mul_of_nonneg_left hnorm_inv hR_pos.le
      calc volume.real (faceLayer ν a R k)
          ≤ volume.real S := ENNReal.toReal_mono hS_fin (measure_mono hfl_sub)
        _ ≤ Ck k * (R * ρ₀) ^ (d - 1) := hCk k (R * ρ₀) hRρ_ge (R * a k)
        _ = Ck k * ρ₀ ^ (d - 1) * R ^ (d - 1) := by rw [mul_pow]; ring
    calc ∑ k : Fin m, volume.real (faceLayer ν a R k)
        ≤ ∑ k : Fin m, Ck k * ρ₀ ^ (d - 1) * R ^ (d - 1) := Finset.sum_le_sum fun k _ => hterm k
      _ = (∑ k : Fin m, Ck k * ρ₀ ^ (d - 1)) * R ^ (d - 1) := (Finset.sum_mul ..).symm
      _ ≤ CP * R ^ (d - 1) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR_pos.le _)
          dsimp only [CP]
          linarith
  set c3 : ℝ := c1 * c2 * (v / 2) ^ (1 - 1 / (d : ℝ))
  have hc3_pos : 0 < c3 := mul_pos (mul_pos hc1 hc2) (Real.rpow_pos_of_pos (half_pos hv_pos) _)
  refine ⟨c3 / (2 * CP), div_pos hc3_pos (by linarith), ?_⟩
  intro c
  obtain ⟨C, R₀, hC, hR₀, hrec⟩ := recovery hd c hν hinj ha hbdd
  set R : ℝ := max (max R₀ (2 * C / v)) (max (2 / v) (2 * γ * C / c3))
  have hR₀_le : R₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR1 : 1 ≤ R := hR₀.trans hR₀_le
  have hR_pos : 0 < R := by linarith
  have hR_pow_d : R * R ^ (d - 1) = R ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel hd1]
  have hR_pow_dm1 : R * R ^ (d - 2) = R ^ (d - 1) := by
    rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
  have hR_vol1 : C * R ^ (d - 1) ≤ (v / 2) * R ^ d := by
    have h1 : 2 * C / v ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : 2 * C ≤ R * v := (div_le_iff₀ hv_pos).mp h1
    have h3 : C ≤ (v / 2) * R := by linarith
    calc C * R ^ (d - 1)
        ≤ (v / 2) * R * R ^ (d - 1) := mul_le_mul_of_nonneg_right h3 (pow_nonneg hR_pos.le _)
      _ = (v / 2) * (R * R ^ (d - 1)) := by ring
      _ = (v / 2) * R ^ d := by rw [hR_pow_d]
  have hR_vol2 : 1 ≤ (v / 2) * R ^ d := by
    have h1 : 2 / v ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : 2 ≤ R * v := (div_le_iff₀ hv_pos).mp h1
    have h3 : 1 ≤ (v / 2) * R := by linarith
    have h4 : R ≤ R ^ d := by
      calc R = R * 1 := (mul_one R).symm
        _ ≤ R * R ^ (d - 1) := mul_le_mul_of_nonneg_left (one_le_pow₀ hR1) hR_pos.le
        _ = R ^ d := hR_pow_d
    have h5 : (v / 2) * R ≤ (v / 2) * R ^ d := mul_le_mul_of_nonneg_left h4 (by linarith)
    linarith
  have hR_err : γ * C * R ^ (d - 2) ≤ (c3 / 2) * R ^ (d - 1) := by
    have h1 : 2 * γ * C / c3 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : 2 * γ * C ≤ R * c3 := (div_le_iff₀ hc3_pos).mp h1
    have h3 : γ * C ≤ (c3 / 2) * R := by linarith
    calc γ * C * R ^ (d - 2)
        ≤ (c3 / 2) * R * R ^ (d - 2) := mul_le_mul_of_nonneg_right h3 (pow_nonneg hR_pos.le _)
      _ = (c3 / 2) * (R * R ^ (d - 2)) := by ring
      _ = (c3 / 2) * R ^ (d - 1) := by rw [hR_pow_dm1]
  obtain ⟨Ω, N, hΩ_open, hΩ_ne, hΩ_bdd, hΩ_symm, _, hN_le, hθ_ach, _⟩ := hrec R hR₀_le
  have hΩ_symm' : volume.real (symmDiff Ω (dilate R P)) ≤ C * R ^ (d - 1) := hΩ_symm
  have hΩ_vol : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have h_dil_vol : volume.real (dilate R P) = v * R ^ d := by
    change (volume (dilate R P)).toReal = (volume P).toReal * R ^ d
    rw [volume_dilate hR_pos, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR_pos.le d)]
    ring
  have h_dil_fin : volume (dilate R P) ≠ ⊤ := by
    rw [volume_dilate hR_pos]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_ne_top
  have h_symm_fin : volume (symmDiff Ω (dilate R P)) ≠ ⊤ := by
    have hsub : symmDiff Ω (dilate R P) ⊆ Ω ∪ dilate R P := by
      intro x hx
      rcases Set.mem_symmDiff.mp hx with ⟨hx', _⟩ | ⟨hx', _⟩
      · exact Or.inl hx'
      · exact Or.inr hx'
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hΩ_vol, h_dil_fin⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
  have h_vol_diff :
      volume.real (dilate R P) ≤ volume.real Ω + volume.real (symmDiff Ω (dilate R P)) := by
    have hsub : dilate R P ⊆ Ω ∪ symmDiff Ω (dilate R P) := by
      intro x hx
      by_cases h : x ∈ Ω
      · exact Or.inl h
      · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hx, h⟩))
    have hle : volume (dilate R P) ≤ volume Ω + volume (symmDiff Ω (dilate R P)) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    calc volume.real (dilate R P)
        ≤ (volume Ω + volume (symmDiff Ω (dilate R P))).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hΩ_vol, h_symm_fin⟩) hle
      _ = volume.real Ω + volume.real (symmDiff Ω (dilate R P)) :=
          ENNReal.toReal_add hΩ_vol h_symm_fin
  have hhalf : (v / 2) * R ^ d = v * R ^ d - (v / 2) * R ^ d := by ring
  have hΩ_vol_ge : (v / 2) * R ^ d ≤ volume.real Ω := by linarith
  have hΩ_vol_one : 1 ≤ volume.real Ω := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_le : 1 - 1 / (d : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (d : ℝ) := by positivity
    linarith
  have hexp_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd1) hd_pos.le
    linarith
  have hmin_eq : min (volume.real Ω) (volume.real Ω ^ (1 - 1 / (d : ℝ))) =
      volume.real Ω ^ (1 - 1 / (d : ℝ)) := by
    apply min_eq_right
    calc volume.real Ω ^ (1 - 1 / (d : ℝ))
        ≤ volume.real Ω ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΩ_vol_one hexp_le
      _ = volume.real Ω := Real.rpow_one _
  have hrpow_eq :
      ((v / 2) * R ^ d) ^ (1 - 1 / (d : ℝ)) = (v / 2) ^ (1 - 1 / (d : ℝ)) * R ^ (d - 1) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast R d, ← Real.rpow_mul hR_pos.le]
    have hexp : (d : ℝ) * (1 - 1 / (d : ℝ)) = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd1, Nat.cast_one, mul_sub, mul_one, mul_one_div_cancel hd_pos.ne']
    rw [hexp, Real.rpow_natCast]
  have h_exc_lower : c3 * R ^ (d - 1) ≤ excess γ Ω := by
    have h1 : ((v / 2) * R ^ d) ^ (1 - 1 / (d : ℝ)) ≤ volume.real Ω ^ (1 - 1 / (d : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hΩ_vol_ge hexp_nn
    calc c3 * R ^ (d - 1)
        = c1 * (c2 * ((v / 2) ^ (1 - 1 / (d : ℝ)) * R ^ (d - 1))) := by simp only [c3]; ring
      _ = c1 * (c2 * ((v / 2) * R ^ d) ^ (1 - 1 / (d : ℝ))) := by rw [hrpow_eq]
      _ ≤ c1 * (c2 * volume.real Ω ^ (1 - 1 / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hc2.le) hc1.le
      _ = c1 * (c2 * min (volume.real Ω) (volume.real Ω ^ (1 - 1 / (d : ℝ)))) := by rw [hmin_eq]
      _ ≤ c1 * vExc Ω := mul_le_mul_of_nonneg_left (h_vexc Ω hΩ_meas hΩ_vol) hc1.le
      _ ≤ excess γ Ω := h_exc Ω hΩ_open hΩ_ne hΩ_vol
  set M : ℝ := ((∑ k, N k : ℕ) : ℝ)
  haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure hγ
  have hint1 : Integrable (fun θ => M * (c.sea θ + c.states θ)) (rieszMeasure γ) :=
    (c.integrable hγ).const_mul M
  have hint2 : Integrable (fun _ : ℝ => C * R ^ (d - 2)) (rieszMeasure γ) := integrable_const _
  have h_exc_upper : excess γ Ω ≤ M * c.cellEnergy γ + γ * C * R ^ (d - 2) := by
    have h1 := excess_le_of_achieves hd1 hγ hΩ_open hΩ_ne hΩ_vol (hint1.add hint2)
      (fun θ hθ => by
        obtain ⟨T, K, hach, hineq, _⟩ := hθ_ach θ hθ
        exact ⟨T, K, hach, hineq⟩)
    calc excess γ Ω
        ≤ ∫ θ, (M * (c.sea θ + c.states θ) + C * R ^ (d - 2)) ∂(rieszMeasure γ) := h1
      _ = (∫ θ, M * (c.sea θ + c.states θ) ∂(rieszMeasure γ)) +
            (∫ _θ, C * R ^ (d - 2) ∂(rieszMeasure γ)) := integral_add hint1 hint2
      _ = M * c.cellEnergy γ + γ * C * R ^ (d - 2) := by
          rw [integral_const_mul, integral_const, smul_eq_mul]
          have hμ : (rieszMeasure γ).real univ = γ := by
            change (rieszMeasure γ univ).toReal = γ
            rw [rieszMeasure_univ hγ, ENNReal.toReal_ofReal (by linarith)]
          rw [hμ]
          change M * c.cellEnergy γ + γ * (C * R ^ (d - 2)) =
            M * c.cellEnergy γ + γ * C * R ^ (d - 2)
          ring
  have hM_sig : (c3 / 2) * R ^ (d - 1) ≤ M * c.cellEnergy γ := by
    have hhalf_c3 : (c3 / 2) * R ^ (d - 1) = c3 * R ^ (d - 1) - (c3 / 2) * R ^ (d - 1) := by ring
    linarith
  have hRpow_pos : 0 < R ^ (d - 1) := pow_pos hR_pos _
  have hM_nn : 0 ≤ M := Nat.cast_nonneg _
  have hsig_pos : 0 < c.cellEnergy γ := by
    have hpos : 0 < M * c.cellEnergy γ := lt_of_lt_of_le (mul_pos (half_pos hc3_pos) hRpow_pos) hM_sig
    by_contra h
    have hle : c.cellEnergy γ ≤ 0 := not_lt.mp h
    have hneg : 0 ≤ M * (-c.cellEnergy γ) := mul_nonneg hM_nn (neg_nonneg.mpr hle)
    rw [mul_neg] at hneg
    linarith
  have hS_pos : 0 < (2 * c.S) ^ (d - 1) := pow_pos (by linarith [c.one_le]) (d - 1)
  have hM_bound : M * (2 * c.S) ^ (d - 1) ≤ CP * R ^ (d - 1) := by
    calc M * (2 * c.S) ^ (d - 1)
        = (∑ k : Fin m, (N k : ℝ)) * (2 * c.S) ^ (d - 1) := by simp only [M, Nat.cast_sum]
      _ = ∑ k : Fin m, (N k : ℝ) * (2 * c.S) ^ (d - 1) := Finset.sum_mul ..
      _ ≤ ∑ k : Fin m, volume.real (faceLayer ν a R k) := Finset.sum_le_sum fun k _ => hN_le k
      _ ≤ CP * R ^ (d - 1) := hCP R hR1
  have hkey : (c3 / 2) * R ^ (d - 1) * (2 * c.S) ^ (d - 1) ≤ CP * R ^ (d - 1) * c.cellEnergy γ := by
    calc (c3 / 2) * R ^ (d - 1) * (2 * c.S) ^ (d - 1)
        ≤ M * c.cellEnergy γ * (2 * c.S) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hM_sig hS_pos.le
      _ = M * (2 * c.S) ^ (d - 1) * c.cellEnergy γ := by ring
      _ ≤ CP * R ^ (d - 1) * c.cellEnergy γ :=
          mul_le_mul_of_nonneg_right hM_bound hsig_pos.le
  have hkey' : (c3 / 2) * (2 * c.S) ^ (d - 1) ≤ CP * c.cellEnergy γ := by
    have : ((c3 / 2) * (2 * c.S) ^ (d - 1)) * R ^ (d - 1) ≤ (CP * c.cellEnergy γ) * R ^ (d - 1) := by
      linarith [show ((c3 / 2) * (2 * c.S) ^ (d - 1)) * R ^ (d - 1) =
          (c3 / 2) * R ^ (d - 1) * (2 * c.S) ^ (d - 1) by ring,
        show (CP * c.cellEnergy γ) * R ^ (d - 1) = CP * R ^ (d - 1) * c.cellEnergy γ by ring]
    exact le_of_mul_le_mul_right this hRpow_pos
  rw [le_div_iff₀ hS_pos, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 2 * CP)]
  linarith [show c3 * (2 * c.S) ^ (d - 1) = 2 * ((c3 / 2) * (2 * c.S) ^ (d - 1)) by ring,
    show c.cellEnergy γ * (2 * CP) = 2 * (CP * c.cellEnergy γ) by ring]

theorem cells_bddBelow [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) :
    BddBelow (range fun c : Cell d => c.cellEnergy γ / (2 * c.S) ^ (d - 1)) := by
  obtain ⟨s₀, _, hs₀⟩ := cell_energy_lower (d := d) hd hγ
  exact ⟨s₀, by rintro _ ⟨c, rfl⟩; exact hs₀ c⟩

theorem surfaceConst_pos [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) : 0 < surfaceConst γ d := by
  obtain ⟨s₀, hs₀_pos, hs₀⟩ := cell_energy_lower (d := d) hd hγ
  obtain ⟨c₀, _, _, _⟩ := exists_flat_cell (d := d)
  have hle : s₀ ≤ sInf (range fun c : Cell d => c.cellEnergy γ / (2 * c.S) ^ (d - 1)) :=
    le_csInf ⟨_, ⟨c₀, rfl⟩⟩ (by rintro _ ⟨c, rfl⟩; exact hs₀ c)
  exact lt_of_lt_of_le hs₀_pos hle

theorem surfaceConst_le [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (c : Cell d) :
    surfaceConst γ d * (2 * c.S) ^ (d - 1) ≤ c.cellEnergy γ := by
  have hS : 0 < (2 * c.S) ^ (d - 1) := pow_pos (by linarith [c.one_le]) (d - 1)
  have hle : surfaceConst γ d ≤ c.cellEnergy γ / (2 * c.S) ^ (d - 1) :=
    csInf_le (cells_bddBelow hd hγ) ⟨c, rfl⟩
  exact (le_div_iff₀ hS).mp hle

theorem exists_cell_lt [NeZero d] {γ ξ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hξ : 0 < ξ) :
    ∃ c : Cell d, c.cellEnergy γ ≤ (surfaceConst γ d + ξ) * (2 * c.S) ^ (d - 1) := by
  obtain ⟨c₀, _, _, _⟩ := exists_flat_cell (d := d)
  have hne : (range fun c : Cell d => c.cellEnergy γ / (2 * c.S) ^ (d - 1)).Nonempty :=
    ⟨_, ⟨c₀, rfl⟩⟩
  have hlt : sInf (range fun c : Cell d => c.cellEnergy γ / (2 * c.S) ^ (d - 1)) <
      surfaceConst γ d + ξ := lt_add_of_pos_right _ hξ
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hne hlt
  refine ⟨c, ?_⟩
  have hS : 0 < (2 * c.S) ^ (d - 1) := pow_pos (by linarith [c.one_le]) (d - 1)
  exact (div_le_iff₀ hS).mp hc.le

end OptimalBalls

end
