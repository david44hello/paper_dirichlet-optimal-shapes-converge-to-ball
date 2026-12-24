-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Main

/-! # Theorem 1.3 of the paper: sums of eigenvalues -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- A state with trace `j` bounds the sum of the first `j` eigenvalues. -/
theorem eigenvalueSum_le_of_achieves (hd : 1 ≤ d) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hvol : volume Ω ≠ ⊤) {j : ℕ} {K : ℝ} (h : Achieves Ω (j : ℝ) K) : eigenvalueSum Ω j ≤ K := by
  rcases j with _ | j
  · have h0 := h 0
    have hr : rieszMean 1 Ω 0 = 0 := by
      simp only [rieszMean_eq_tsum]
      have hterm : ∀ k, (max (0 - dirichletEigenvalue Ω k) 0) ^ (1 : ℝ) = 0 := fun k => by
        rw [Real.rpow_one]
        exact max_eq_right (by linarith [eigenvalue_nonneg Ω k])
      simp only [hterm, tsum_zero]
    simp only [eigenvalueSum, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero,
      zero_sub, hr] at h0 ⊢
    linarith
  · set θ := dirichletEigenvalue Ω j
    have hθ := h θ
    have hmono := eigenvalue_mono hd hΩ hne
    have hr : rieszMean 1 Ω θ = ((j + 1 : ℕ) : ℝ) * θ - eigenvalueSum Ω (j + 1) := by
      unfold eigenvalueSum
      rw [rieszMean_eq_tsum]
      simp only [Real.rpow_one]
      rw [tsum_eq_sum (s := Finset.range (j + 1))]
      · have hsum : ∑ k ∈ Finset.range (j + 1), max (θ - dirichletEigenvalue Ω k) 0 =
            ∑ k ∈ Finset.range (j + 1), (θ - dirichletEigenvalue Ω k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact max_eq_left (sub_nonneg.mpr (hmono hk'))
        rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · intro k hk
        have hk' : j ≤ k := by
          rw [Finset.mem_range] at hk
          omega
        exact max_eq_right (sub_nonpos.mpr (hmono hk'))
    have hcomm : ((j + 1 : ℕ) : ℝ) * θ = θ * ((j + 1 : ℕ) : ℝ) := mul_comm _ _
    rw [hr] at hθ
    linarith

theorem eigenvalueSum_dilate {R : ℝ} (hR : 0 < R) (A : Set (E d)) (j : ℕ) :
    eigenvalueSum (dilate R A) j = R⁻¹ ^ 2 * eigenvalueSum A j := by
  unfold eigenvalueSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => eigenvalue_dilate hR A k

private lemma weylConst_one_eq_seaEnergy (d : ℕ) : weylConst 1 d = seaEnergy d 1 := by
  simp only [weylConst, seaEnergy, Real.rpow_one]

private lemma sqrt_lam_eq_rpow {x : ℝ} (hx : 0 < x) :
    Real.sqrt (x ^ (2 / (d : ℝ))) = x ^ (1 / (d : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hx)]
  congr 1
  ring

private lemma rpow_one_div_pow (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    (x ^ (1 / (d : ℝ))) ^ d = x := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx), one_div_mul_cancel hd0, Real.rpow_one]

private lemma lam_mul_R_pow_sub_one (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    x ^ (2 / (d : ℝ)) * (Real.sqrt (x ^ (2 / (d : ℝ)))) ^ (d - 1) = x ^ (1 + 1 / (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sqrt_lam_eq_rpow hx, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx),
    ← Real.rpow_add hx, Nat.cast_sub hd, Nat.cast_one]
  congr 1
  rw [mul_sub, mul_one, one_div_mul_cancel hd0]
  ring

private lemma lam_rpow_one_add_half (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    (x ^ (2 / (d : ℝ))) ^ (1 + (d : ℝ) / 2) = x ^ (2 / (d : ℝ)) * x := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlam : 0 < x ^ (2 / (d : ℝ)) := Real.rpow_pos_of_pos hx _
  rw [Real.rpow_add hlam, Real.rpow_one, ← Real.rpow_mul (le_of_lt hx)]
  congr 1
  have hexp : 2 / (d : ℝ) * ((d : ℝ) / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm (2 : ℝ), div_self (by positivity)]
  rw [hexp, Real.rpow_one]

private lemma lam_mul_main_term (hd : 1 ≤ d) {j : ℕ} (hj : 1 ≤ j) :
    ((j : ℝ) / seaDensity d 1) ^ (2 / (d : ℝ)) *
      ((j : ℝ) - seaEnergy d 1 * ((j : ℝ) / seaDensity d 1)) =
      sumConst d * (j : ℝ) ^ (1 + 2 / (d : ℝ)) := by
  have hρ : 0 < seaDensity d 1 := seaDensity_pos hd
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hL : seaEnergy d 1 = 2 / ((d : ℝ) + 2) * seaDensity d 1 := by
    rw [← weylConst_one_eq_seaEnergy, weylConst_one_eq hd]
  have hfrac : (1 : ℝ) - 2 / ((d : ℝ) + 2) = (d : ℝ) / ((d : ℝ) + 2) := by
    rw [eq_div_iff hd2, sub_mul, one_mul, div_mul_cancel₀ _ hd2]
    ring
  have hsub : (j : ℝ) - seaEnergy d 1 * ((j : ℝ) / seaDensity d 1) =
      (d : ℝ) / ((d : ℝ) + 2) * (j : ℝ) := by
    rw [hL, mul_assoc, mul_div_cancel₀ _ (ne_of_gt hρ)]
    calc (j : ℝ) - 2 / ((d : ℝ) + 2) * (j : ℝ)
        = (1 - 2 / ((d : ℝ) + 2)) * (j : ℝ) := by ring
      _ = (d : ℝ) / ((d : ℝ) + 2) * (j : ℝ) := by rw [hfrac]
  rw [hsub, Real.div_rpow (le_of_lt hj0) (le_of_lt hρ), div_eq_mul_inv,
    ← Real.rpow_neg (le_of_lt hρ), ← neg_div, sumConst,
    Real.rpow_add hj0, Real.rpow_one]
  ring

private lemma eigenvalueSum_ge_excess (hd : 1 ≤ d) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hvol : volume Ω = 1) {j : ℕ} (hj : 1 ≤ j) :
    sumConst d * (j : ℝ) ^ (1 + 2 / (d : ℝ)) +
      ((j : ℝ) / seaDensity d 1) ^ (2 / (d : ℝ)) *
        excess 1 (dilate (Real.sqrt (((j : ℝ) / seaDensity d 1) ^ (2 / (d : ℝ)))) Ω)
      ≤ eigenvalueSum Ω j := by
  have hρ : 0 < seaDensity d 1 := seaDensity_pos hd
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hx : 0 < (j : ℝ) / seaDensity d 1 := div_pos hj0 hρ
  set lam := ((j : ℝ) / seaDensity d 1) ^ (2 / (d : ℝ))
  have hlam : 0 < lam := Real.rpow_pos_of_pos hx _
  have hfin : volume Ω ≠ ⊤ := by rw [hvol]; exact ENNReal.one_ne_top
  have hne : Ω.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty] at hvol
    exact zero_ne_one hvol
  have hvr : volume.real Ω = 1 := by
    rw [Measure.real, hvol, ENNReal.toReal_one]
  have hge := eigenvalueSum_ge hd hΩ hne hfin j lam
  have hsc := excess_scaling (d := d) 1 hlam Ω
  rw [hvr, mul_one, Real.rpow_one, weylConst_one_eq_seaEnergy, lam_rpow_one_add_half hd hx] at hsc
  have heq : sumConst d * (j : ℝ) ^ (1 + 2 / (d : ℝ)) +
      lam * excess 1 (dilate (Real.sqrt lam) Ω) = lam * (j : ℝ) - rieszMean 1 Ω lam := by
    rw [← lam_mul_main_term hd hj]
    have h1 : lam * excess 1 (dilate (Real.sqrt lam) Ω) =
        seaEnergy d 1 * (lam * ((j : ℝ) / seaDensity d 1)) - rieszMean 1 Ω lam := by linarith
    rw [h1]
    ring
  linarith

private lemma tendsto_R (hd : 1 ≤ d) :
    Tendsto (fun j : ℕ => ((j : ℝ) / seaDensity d 1) ^ (1 / (d : ℝ))) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hρ : 0 < seaDensity d 1 := seaDensity_pos hd
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨N, hN⟩ := exists_nat_ge (M' ^ d * seaDensity d 1)
  refine ⟨max N 1, fun j hj => ?_⟩
  have hNj : (N : ℝ) ≤ j := Nat.cast_le.mpr (le_trans (le_max_left N 1) hj)
  have hM'le : M' ^ d ≤ (j : ℝ) / seaDensity d 1 := (le_div_iff₀ hρ).mpr (le_trans hN hNj)
  have hpow : (M' ^ d) ^ (1 / (d : ℝ)) = M' := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM'), mul_one_div_cancel hd0, Real.rpow_one]
  calc M ≤ M' := le_max_left M 1
    _ = (M' ^ d) ^ (1 / (d : ℝ)) := hpow.symm
    _ ≤ ((j : ℝ) / seaDensity d 1) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (le_of_lt hM') d) hM'le (by positivity)

private lemma seaDensity_eq_mul {θ : ℝ} (hθ : 0 < θ) :
    seaDensity d θ = Real.sqrt θ ^ d * seaDensity d 1 := by
  have hsq : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have hset : {ξ : E d | kin ξ < θ} = dilate (Real.sqrt θ) {ξ : E d | kin ξ < 1} := by
    ext ξ
    change kin ξ < θ ↔ kin ((Real.sqrt θ)⁻¹ • ξ) < 1
    simp only [kin, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsq]
    have heq : (2 * Real.pi * ((Real.sqrt θ)⁻¹ * ‖ξ‖)) ^ 2 = (2 * Real.pi * ‖ξ‖) ^ 2 / θ := by
      calc (2 * Real.pi * ((Real.sqrt θ)⁻¹ * ‖ξ‖)) ^ 2
          = (2 * Real.pi * ‖ξ‖) ^ 2 * (Real.sqrt θ)⁻¹ ^ 2 := by ring
        _ = (2 * Real.pi * ‖ξ‖) ^ 2 * (Real.sqrt θ ^ 2)⁻¹ := by rw [inv_pow]
        _ = (2 * Real.pi * ‖ξ‖) ^ 2 / θ := by rw [Real.sq_sqrt (le_of_lt hθ), div_eq_mul_inv]
    rw [heq, div_lt_one hθ]
  simp only [seaDensity, Measure.real, hset, volume_dilate hsq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hsq) d)]

private lemma seaDensity_strictMono (hd : 1 ≤ d) {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) :
    seaDensity d θ₁ < seaDensity d θ₂ := by
  rw [seaDensity_eq_mul h1, seaDensity_eq_mul (h1.trans h12)]
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (Real.sqrt_lt_sqrt (le_of_lt h1) h12) (Real.sqrt_nonneg _) (by omega))
    (seaDensity_pos hd)

private lemma seaEnergy_sub_density_add_kinetic {τ : ℝ} (_ : 0 < τ) :
    seaEnergy d 1 - seaDensity d τ + seaKinetic d τ ≤
      |τ - 1| * |seaDensity d τ - seaDensity d 1| := by
  have hkin_cont : Continuous (kin (d := d)) := (continuous_const.mul continuous_norm).pow 2
  have hS_meas : ∀ θ : ℝ, MeasurableSet {ξ : E d | kin ξ < θ} := fun θ =>
    (isOpen_lt hkin_cont continuous_const).measurableSet
  have hS_sub : ∀ θ : ℝ, {ξ : E d | kin ξ < θ} ⊆ Metric.closedBall (0 : E d) (max θ 0 + 1) := by
    intro θ ξ hξ
    change kin ξ < θ at hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h1 : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := le_mul_of_one_le_left (norm_nonneg ξ) hpi
    have h2 : ‖ξ‖ ^ 2 ≤ kin ξ := by
      dsimp only [kin]
      nlinarith [norm_nonneg ξ]
    have h3 : max θ 0 < (max θ 0 + 1) ^ 2 := by nlinarith [le_max_right θ 0]
    have h4 : ‖ξ‖ ^ 2 < (max θ 0 + 1) ^ 2 := lt_of_le_of_lt (h2.trans (le_of_lt hξ))
      (lt_of_le_of_lt (le_max_left θ 0) h3)
    nlinarith [norm_nonneg ξ, le_max_right θ 0]
  have hS_fin : ∀ θ : ℝ, volume {ξ : E d | kin ξ < θ} < ⊤ := fun θ =>
    lt_of_le_of_lt (measure_mono (hS_sub θ))
      (isCompact_closedBall (0 : E d) (max θ 0 + 1)).measure_lt_top
  have hS_int_kin : ∀ θ : ℝ, IntegrableOn (kin (d := d)) {ξ : E d | kin ξ < θ} := fun θ =>
    (hkin_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E d) (max θ 0 + 1))).mono_set (hS_sub θ)
  have hS_int_one : ∀ θ : ℝ, IntegrableOn (fun _ : E d => (1 : ℝ)) {ξ : E d | kin ξ < θ} := fun θ =>
    (continuousOn_const.integrableOn_compact
      (isCompact_closedBall (0 : E d) (max θ 0 + 1))).mono_set (hS_sub θ)
  have hE1 : seaEnergy d 1 = seaDensity d 1 - seaKinetic d 1 := by
    simpa using seaEnergy_eq (d := d) 1 zero_le_one
  rcases le_or_gt 1 τ with h1τ | hτ1
  · set S₁ : Set (E d) := {ξ | kin ξ < 1}
    set Sτ : Set (E d) := {ξ | kin ξ < τ}
    set A : Set (E d) := Sτ \ S₁
    have hsub : S₁ ⊆ Sτ := fun ξ hξ => lt_of_lt_of_le hξ h1τ
    have hA_meas : MeasurableSet A := (hS_meas τ).diff (hS_meas 1)
    have hA_fin : volume A < ⊤ := lt_of_le_of_lt (measure_mono diff_subset) (hS_fin τ)
    have hvol_eq : volume Sτ = volume S₁ + volume A := by
      conv_lhs => rw [← Set.union_diff_cancel hsub]
      exact measure_union disjoint_sdiff_self_right hA_meas
    have hS1_ne : volume S₁ ≠ ⊤ := ne_of_lt (hS_fin 1)
    have hvol_diff : seaDensity d τ - seaDensity d 1 = volume.real A := by
      change (volume Sτ).toReal - (volume S₁).toReal = (volume A).toReal
      rw [hvol_eq, ENNReal.toReal_add hS1_ne (ne_of_lt hA_fin)]
      ring
    have hA_int_kin : IntegrableOn (kin (d := d)) A := (hS_int_kin τ).mono_set diff_subset
    have hS1_int_kin : IntegrableOn (kin (d := d)) S₁ := hS_int_kin 1
    have hkin_eq : seaKinetic d τ = seaKinetic d 1 + ∫ ξ in A, kin ξ := by
      change ∫ ξ in Sτ, kin ξ = (∫ ξ in S₁, kin ξ) + ∫ ξ in A, kin ξ
      conv_lhs => rw [← Set.union_diff_cancel hsub]
      exact setIntegral_union disjoint_sdiff_self_right hA_meas hS1_int_kin hA_int_kin
    have hA_int_one : IntegrableOn (fun _ : E d => (1 : ℝ)) A := (hS_int_one τ).mono_set diff_subset
    have hA_int_c : IntegrableOn (fun _ : E d => τ - 1) A :=
      (continuousOn_const.integrableOn_compact
        (isCompact_closedBall (0 : E d) (max τ 0 + 1))).mono_set (diff_subset.trans (hS_sub τ))
    have h1_int : ∫ _ in A, (1 : ℝ) = volume.real A := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    have hc_int : ∫ _ in A, (τ - 1) = volume.real A * (τ - 1) := by
      rw [setIntegral_const, smul_eq_mul]
    have hmono : ∫ ξ in A, (kin ξ - 1) ≤ ∫ _ in A, (τ - 1) :=
      setIntegral_mono_on (Integrable.sub hA_int_kin hA_int_one) hA_int_c hA_meas fun ξ hξ => by
        have hlt : kin ξ < τ := hξ.1
        linarith
    have hsub_int : (∫ ξ in A, kin ξ) - volume.real A = ∫ ξ in A, (kin ξ - 1) := by
      rw [← h1_int, ← integral_sub hA_int_kin hA_int_one]
    have hvol_nn : 0 ≤ volume.real A := by rw [Measure.real]; exact ENNReal.toReal_nonneg
    rw [abs_of_nonneg (sub_nonneg.mpr h1τ), hvol_diff, abs_of_nonneg hvol_nn]
    linarith [show (τ - 1) * volume.real A = volume.real A * (τ - 1) by ring]
  · set S₁ : Set (E d) := {ξ | kin ξ < 1}
    set Sτ : Set (E d) := {ξ | kin ξ < τ}
    set A : Set (E d) := S₁ \ Sτ
    have hsub : Sτ ⊆ S₁ := fun ξ hξ => lt_trans hξ hτ1
    have hA_meas : MeasurableSet A := (hS_meas 1).diff (hS_meas τ)
    have hA_fin : volume A < ⊤ := lt_of_le_of_lt (measure_mono diff_subset) (hS_fin 1)
    have hvol_eq : volume S₁ = volume Sτ + volume A := by
      conv_lhs => rw [← Set.union_diff_cancel hsub]
      exact measure_union disjoint_sdiff_self_right hA_meas
    have hSτ_ne : volume Sτ ≠ ⊤ := ne_of_lt (hS_fin τ)
    have hvol_diff : seaDensity d 1 - seaDensity d τ = volume.real A := by
      change (volume S₁).toReal - (volume Sτ).toReal = (volume A).toReal
      rw [hvol_eq, ENNReal.toReal_add hSτ_ne (ne_of_lt hA_fin)]
      ring
    have hA_int_kin : IntegrableOn (kin (d := d)) A := (hS_int_kin 1).mono_set diff_subset
    have hSτ_int_kin : IntegrableOn (kin (d := d)) Sτ := hS_int_kin τ
    have hkin_eq : seaKinetic d 1 = seaKinetic d τ + ∫ ξ in A, kin ξ := by
      change ∫ ξ in S₁, kin ξ = (∫ ξ in Sτ, kin ξ) + ∫ ξ in A, kin ξ
      conv_lhs => rw [← Set.union_diff_cancel hsub]
      exact setIntegral_union disjoint_sdiff_self_right hA_meas hSτ_int_kin hA_int_kin
    have hA_int_one : IntegrableOn (fun _ : E d => (1 : ℝ)) A := (hS_int_one 1).mono_set diff_subset
    have hA_int_c : IntegrableOn (fun _ : E d => 1 - τ) A :=
      (continuousOn_const.integrableOn_compact
        (isCompact_closedBall (0 : E d) (max (1 : ℝ) 0 + 1))).mono_set (diff_subset.trans (hS_sub 1))
    have h1_int : ∫ _ in A, (1 : ℝ) = volume.real A := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    have hc_int : ∫ _ in A, (1 - τ) = volume.real A * (1 - τ) := by
      rw [setIntegral_const, smul_eq_mul]
    have hmono : ∫ ξ in A, (1 - kin ξ) ≤ ∫ _ in A, (1 - τ) :=
      setIntegral_mono_on (Integrable.sub hA_int_one hA_int_kin) hA_int_c hA_meas fun ξ hξ => by
        have hge : τ ≤ kin ξ := not_lt.mp hξ.2
        linarith
    have hsub_int : volume.real A - ∫ ξ in A, kin ξ = ∫ ξ in A, (1 - kin ξ) := by
      rw [← h1_int, ← integral_sub hA_int_one hA_int_kin]
    have hvol_nn : 0 ≤ volume.real A := by rw [Measure.real]; exact ENNReal.toReal_nonneg
    have habs_ρ : |seaDensity d τ - seaDensity d 1| = volume.real A := by
      rw [show seaDensity d τ - seaDensity d 1 = -volume.real A by linarith, abs_neg,
        abs_of_nonneg hvol_nn]
    rw [abs_of_neg (sub_neg.mpr hτ1), neg_sub, habs_ρ]
    linarith [show (1 - τ) * volume.real A = volume.real A * (1 - τ) by ring]

private lemma achieves_convex {Ω : Set (E d)} {T₁ K₁ T₂ K₂ α : ℝ}
    (h1 : Achieves Ω T₁ K₁) (h2 : Achieves Ω T₂ K₂) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Achieves Ω ((1 - α) * T₁ + α * T₂) ((1 - α) * K₁ + α * K₂) := by
  intro θ
  have h1' := mul_le_mul_of_nonneg_left (h1 θ) (sub_nonneg.mpr hα1)
  have h2' := mul_le_mul_of_nonneg_left (h2 θ) hα0
  have hlin : (1 - α) * (θ * T₁ - K₁) + α * (θ * T₂ - K₂) =
      θ * ((1 - α) * T₁ + α * T₂) - ((1 - α) * K₁ + α * K₂) := by ring
  have hrhs : (1 - α) * rieszMean 1 Ω θ + α * rieszMean 1 Ω θ = rieszMean 1 Ω θ := by ring
  linarith

private lemma infSum_set_nonempty (hd : 1 ≤ d) (j : ℕ) :
    {s | ∃ Ω : Set (E d), IsOpen Ω ∧ volume Ω = 1 ∧ s = eigenvalueSum Ω j}.Nonempty :=
  ⟨eigenvalueSum (unitBall d) j, unitBall d, Metric.isOpen_ball, volume_unitBall hd, rfl⟩

private lemma infSum_set_bddBelow (j : ℕ) :
    BddBelow {s | ∃ Ω : Set (E d), IsOpen Ω ∧ volume Ω = 1 ∧ s = eigenvalueSum Ω j} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨Ω, -, -, rfl⟩
  exact Finset.sum_nonneg fun k _ => eigenvalue_nonneg Ω k

private lemma infSum_lower [NeZero d] (hd : 2 ≤ d) (hDG : DeGiorgiStructure d)
    (hiso : IsoperimetricInequality d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      sumConst d * (j : ℝ) ^ (1 + 2 / (d : ℝ)) +
        (surfaceConst 1 d * (perimeter (unitBall d)).toReal - ε) *
          ((j : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ)) ≤ infSum d j := by
  have hd1 : 1 ≤ d := by omega
  have hρ : 0 < seaDensity d 1 := seaDensity_pos hd1
  obtain ⟨R₀, _, hR₀⟩ := excess_lower_uniform (γ := 1) hd le_rfl hDG hiso hε
  have hR_ev : ∀ᶠ j : ℕ in atTop, R₀ ≤ ((j : ℝ) / seaDensity d 1) ^ (1 / (d : ℝ)) :=
    (tendsto_R hd1).eventually (Filter.eventually_ge_atTop R₀)
  filter_upwards [hR_ev, Filter.eventually_ge_atTop 1] with j hRj hj
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hx : 0 < (j : ℝ) / seaDensity d 1 := div_pos hj0 hρ
  set lam := ((j : ℝ) / seaDensity d 1) ^ (2 / (d : ℝ))
  have hlam : 0 < lam := Real.rpow_pos_of_pos hx _
  have hR_eq : Real.sqrt lam = ((j : ℝ) / seaDensity d 1) ^ (1 / (d : ℝ)) :=
    sqrt_lam_eq_rpow hx
  have hlamR : lam * Real.sqrt lam ^ (d - 1) = ((j : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ)) :=
    lam_mul_R_pow_sub_one hd1 hx
  refine le_csInf (infSum_set_nonempty hd1 j) ?_
  rintro _ ⟨Ω, hΩ, hvol, rfl⟩
  have hex := hR₀ (Real.sqrt lam) (by rw [hR_eq]; exact hRj) Ω hΩ hvol
  have hge := eigenvalueSum_ge_excess hd1 hΩ hvol hj
  have hmul := mul_le_mul_of_nonneg_left hex (le_of_lt hlam)
  have hscale : lam * ((surfaceConst 1 d * (perimeter (unitBall d)).toReal - ε) *
      Real.sqrt lam ^ (d - 1)) =
      (surfaceConst 1 d * (perimeter (unitBall d)).toReal - ε) *
        ((j : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ)) := by
    rw [← hlamR]
    ring
  linarith

private lemma infSum_upper [NeZero d] (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      infSum d j ≤ sumConst d * (j : ℝ) ^ (1 + 2 / (d : ℝ)) +
        (surfaceConst 1 d * (perimeter (unitBall d)).toReal + ε) *
          ((j : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  have hρ : 0 < seaDensity d 1 := seaDensity_pos hd1
  set ξ := ε / 3
  have hξ : 0 < ξ := by positivity
  obtain ⟨C, R₀, hC, hR₀_ge, hupper⟩ := upper_set (γ := 1) hd le_rfl hξ
  set δ := min (1 / 2 : ℝ) (ξ / (2 * C))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have h2Cδ : 2 * C * δ ≤ ξ := by
    have h1 : δ ≤ ξ / (2 * C) := min_le_right _ _
    have h2C : 0 < 2 * C := by positivity
    calc 2 * C * δ ≤ 2 * C * (ξ / (2 * C)) := mul_le_mul_of_nonneg_left h1 (le_of_lt h2C)
      _ = ξ := mul_div_cancel₀ ξ (ne_of_gt h2C)
  have hρ_plus : seaDensity d 1 < seaDensity d (1 + δ) :=
    seaDensity_strictMono hd1 zero_lt_one (by linarith)
  have hρ_minus : seaDensity d (1 - δ) < seaDensity d 1 :=
    seaDensity_strictMono hd1 (by linarith) (by linarith)
  set Δ := min (seaDensity d (1 + δ) - seaDensity d 1) (seaDensity d 1 - seaDensity d (1 - δ))
  have hΔ : 0 < Δ := lt_min (sub_pos.mpr hρ_plus) (sub_pos.mpr hρ_minus)
  set R₁ := max R₀ (max (2 * C / Δ) (4 * C ^ 2 / (Δ * ξ)))
  have hR_ev : ∀ᶠ j : ℕ in atTop, R₁ ≤ ((j : ℝ) / seaDensity d 1) ^ (1 / (d : ℝ)) :=
    (tendsto_R hd1).eventually (Filter.eventually_ge_atTop R₁)
  filter_upwards [hR_ev, Filter.eventually_ge_atTop 1] with j hRj hj
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hx : 0 < (j : ℝ) / seaDensity d 1 := div_pos hj0 hρ
  set lam := ((j : ℝ) / seaDensity d 1) ^ (2 / (d : ℝ))
  have hlam : 0 < lam := Real.rpow_pos_of_pos hx _
  set R := Real.sqrt lam
  have hR_eq : R = ((j : ℝ) / seaDensity d 1) ^ (1 / (d : ℝ)) := sqrt_lam_eq_rpow hx
  have hR2 : R ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
  have hlamR : lam * R ^ (d - 1) = ((j : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ)) :=
    lam_mul_R_pow_sub_one hd1 hx
  have hR_ge_R₁ : R₁ ≤ R := by rw [hR_eq]; exact hRj
  have hR_ge_R₀ : R₀ ≤ R := le_trans (le_max_left _ _) hR_ge_R₁
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) hR_ge_R₀
  have hRd_eq : R ^ d = (j : ℝ) / seaDensity d 1 := by
    rw [hR_eq]; exact rpow_one_div_pow hd1 hx
  have hρRd : seaDensity d 1 * R ^ d = (j : ℝ) := by
    rw [hRd_eq]; exact mul_div_cancel₀ _ (ne_of_gt hρ)
  have hRd_split : R ^ d = R * R ^ (d - 1) := by
    conv_lhs => rw [show d = d - 1 + 1 by omega]
    rw [pow_succ]
    ring
  have hR_ge_2C : 2 * C / Δ ≤ R :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR_ge_R₁)
  have hR_ge_4C2 : 4 * C ^ 2 / (Δ * ξ) ≤ R :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge_R₁)
  obtain ⟨Ω₁, hΩ₁_open, hΩ₁_vol, -, hγ1, hτ_all⟩ := hupper R hR_ge_R₀
  obtain ⟨T, K, hTK, hTK_en, hTK_tr⟩ := hγ1 rfl
  have hconv : ∃ τ ∈ Ioc (0 : ℝ) 2, |τ - 1| = δ ∧ Δ ≤ |seaDensity d τ - seaDensity d 1| ∧
      ∃ Tτ Kτ α : ℝ, Achieves Ω₁ Tτ Kτ ∧
        |Tτ - seaDensity d τ * R ^ d| ≤ C * R ^ (d - 1) ∧
        |Kτ - seaKinetic d τ * R ^ d| ≤ C * R ^ (d - 1) ∧
        0 ≤ α ∧ α ≤ 1 ∧ (1 - α) * T + α * Tτ = (j : ℝ) ∧
        α ≤ 2 * C / (|seaDensity d τ - seaDensity d 1| * R) := by
    by_cases hTj : T ≤ (j : ℝ)
    · have hτ_mem : (1 + δ) ∈ Ioc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
      have hτ_abs : |(1 + δ) - 1| = δ := by
        rw [show (1 + δ) - 1 = δ by ring, abs_of_pos hδ_pos]
      have hρ_diff_pos : 0 < seaDensity d (1 + δ) - seaDensity d 1 := sub_pos.mpr hρ_plus
      have habs_ρ : |seaDensity d (1 + δ) - seaDensity d 1| =
          seaDensity d (1 + δ) - seaDensity d 1 := abs_of_pos hρ_diff_pos
      have hΔ_le : Δ ≤ |seaDensity d (1 + δ) - seaDensity d 1| := by
        rw [habs_ρ]; exact min_le_left _ _
      obtain ⟨Tτ, Kτ, hTτKτ, hTτ_tr, hKτ_kin⟩ := hτ_all (1 + δ) hτ_mem
      have h2C_le : 2 * C ≤ (seaDensity d (1 + δ) - seaDensity d 1) * R := by
        have h1 : 2 * C ≤ R * Δ := (div_le_iff₀ hΔ).mp hR_ge_2C
        have h2 : Δ ≤ seaDensity d (1 + δ) - seaDensity d 1 := min_le_left _ _
        have h3 : R * Δ ≤ R * (seaDensity d (1 + δ) - seaDensity d 1) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt hR_pos)
        linarith [show R * (seaDensity d (1 + δ) - seaDensity d 1) =
            (seaDensity d (1 + δ) - seaDensity d 1) * R by ring]
      have hCR_half : C * R ^ (d - 1) ≤ (1 / 2) * (seaDensity d (1 + δ) - seaDensity d 1) * R ^ d := by
        rw [hRd_split]
        have h1 := mul_le_mul_of_nonneg_right h2C_le (pow_nonneg (le_of_lt hR_pos) (d - 1))
        linarith [show (seaDensity d (1 + δ) - seaDensity d 1) * R * R ^ (d - 1) =
            (seaDensity d (1 + δ) - seaDensity d 1) * (R * R ^ (d - 1)) by ring]
      have hTτ_lb : (1 / 2) * (seaDensity d (1 + δ) - seaDensity d 1) * R ^ d ≤ Tτ - (j : ℝ) := by
        have h1 := (abs_le.mp hTτ_tr).1
        linarith [show (seaDensity d (1 + δ) - seaDensity d 1) * R ^ d =
            seaDensity d (1 + δ) * R ^ d - seaDensity d 1 * R ^ d by ring]
      have hhalf_pos : 0 < (1 / 2) * (seaDensity d (1 + δ) - seaDensity d 1) * R ^ d := by
        positivity
      have hdenom_lb : (1 / 2) * (seaDensity d (1 + δ) - seaDensity d 1) * R ^ d ≤ Tτ - T := by
        linarith
      have hdenom_pos : 0 < Tτ - T := lt_of_lt_of_le hhalf_pos hdenom_lb
      set α := ((j : ℝ) - T) / (Tτ - T)
      have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hdenom_pos)
      have hα1 : α ≤ 1 := (div_le_one hdenom_pos).mpr (by linarith)
      have hα_eq : (1 - α) * T + α * Tτ = (j : ℝ) := by
        have hne : Tτ - T ≠ 0 := ne_of_gt hdenom_pos
        calc (1 - ((j : ℝ) - T) / (Tτ - T)) * T + ((j : ℝ) - T) / (Tτ - T) * Tτ
            = T + ((j : ℝ) - T) / (Tτ - T) * (Tτ - T) := by ring
          _ = T + ((j : ℝ) - T) := by rw [div_mul_cancel₀ _ hne]
          _ = (j : ℝ) := by ring
      have hα_le : α ≤ 2 * C / (|seaDensity d (1 + δ) - seaDensity d 1| * R) := by
        rw [habs_ρ]
        have hpos_rhs : 0 < (seaDensity d (1 + δ) - seaDensity d 1) * R :=
          mul_pos hρ_diff_pos hR_pos
        rw [div_le_div_iff₀ hdenom_pos hpos_rhs]
        have hnum : (j : ℝ) - T ≤ C * R ^ (d - 1) := by linarith [(abs_le.mp hTK_tr).1]
        have h1 := mul_le_mul_of_nonneg_right hnum (le_of_lt hpos_rhs)
        have h2 := mul_le_mul_of_nonneg_left hdenom_lb (show (0 : ℝ) ≤ 2 * C by positivity)
        have h3 : C * R ^ (d - 1) * ((seaDensity d (1 + δ) - seaDensity d 1) * R) =
            2 * C * ((1 / 2) * (seaDensity d (1 + δ) - seaDensity d 1) * R ^ d) := by
          rw [hRd_split]; ring
        linarith
      exact ⟨1 + δ, hτ_mem, hτ_abs, hΔ_le, Tτ, Kτ, α, hTτKτ, hTτ_tr, hKτ_kin,
        hα0, hα1, hα_eq, hα_le⟩
    · have hτ_mem : (1 - δ) ∈ Ioc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
      have hτ_abs : |(1 - δ) - 1| = δ := by
        rw [show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      have hρ_diff_pos : 0 < seaDensity d 1 - seaDensity d (1 - δ) := sub_pos.mpr hρ_minus
      have habs_ρ : |seaDensity d (1 - δ) - seaDensity d 1| =
          seaDensity d 1 - seaDensity d (1 - δ) := by
        rw [abs_of_neg (sub_neg.mpr hρ_minus), neg_sub]
      have hΔ_le : Δ ≤ |seaDensity d (1 - δ) - seaDensity d 1| := by
        rw [habs_ρ]; exact min_le_right _ _
      obtain ⟨Tτ, Kτ, hTτKτ, hTτ_tr, hKτ_kin⟩ := hτ_all (1 - δ) hτ_mem
      have h2C_le : 2 * C ≤ (seaDensity d 1 - seaDensity d (1 - δ)) * R := by
        have h1 : 2 * C ≤ R * Δ := (div_le_iff₀ hΔ).mp hR_ge_2C
        have h2 : Δ ≤ seaDensity d 1 - seaDensity d (1 - δ) := min_le_right _ _
        have h3 : R * Δ ≤ R * (seaDensity d 1 - seaDensity d (1 - δ)) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt hR_pos)
        linarith [show R * (seaDensity d 1 - seaDensity d (1 - δ)) =
            (seaDensity d 1 - seaDensity d (1 - δ)) * R by ring]
      have hCR_half : C * R ^ (d - 1) ≤ (1 / 2) * (seaDensity d 1 - seaDensity d (1 - δ)) * R ^ d := by
        rw [hRd_split]
        have h1 := mul_le_mul_of_nonneg_right h2C_le (pow_nonneg (le_of_lt hR_pos) (d - 1))
        linarith [show (seaDensity d 1 - seaDensity d (1 - δ)) * R * R ^ (d - 1) =
            (seaDensity d 1 - seaDensity d (1 - δ)) * (R * R ^ (d - 1)) by ring]
      have hTτ_lb : (1 / 2) * (seaDensity d 1 - seaDensity d (1 - δ)) * R ^ d ≤ (j : ℝ) - Tτ := by
        have h1 := (abs_le.mp hTτ_tr).2
        linarith [show (seaDensity d 1 - seaDensity d (1 - δ)) * R ^ d =
            seaDensity d 1 * R ^ d - seaDensity d (1 - δ) * R ^ d by ring]
      have hhalf_pos : 0 < (1 / 2) * (seaDensity d 1 - seaDensity d (1 - δ)) * R ^ d := by
        positivity
      have hdenom_lb : (1 / 2) * (seaDensity d 1 - seaDensity d (1 - δ)) * R ^ d ≤ T - Tτ := by
        linarith
      have hdenom_pos : 0 < T - Tτ := lt_of_lt_of_le hhalf_pos hdenom_lb
      set α := (T - (j : ℝ)) / (T - Tτ)
      have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hdenom_pos)
      have hα1 : α ≤ 1 := (div_le_one hdenom_pos).mpr (by linarith)
      have hα_eq : (1 - α) * T + α * Tτ = (j : ℝ) := by
        have hne : T - Tτ ≠ 0 := ne_of_gt hdenom_pos
        calc (1 - (T - (j : ℝ)) / (T - Tτ)) * T + (T - (j : ℝ)) / (T - Tτ) * Tτ
            = T - (T - (j : ℝ)) / (T - Tτ) * (T - Tτ) := by ring
          _ = T - (T - (j : ℝ)) := by rw [div_mul_cancel₀ _ hne]
          _ = (j : ℝ) := by ring
      have hα_le : α ≤ 2 * C / (|seaDensity d (1 - δ) - seaDensity d 1| * R) := by
        rw [habs_ρ]
        have hpos_rhs : 0 < (seaDensity d 1 - seaDensity d (1 - δ)) * R :=
          mul_pos hρ_diff_pos hR_pos
        rw [div_le_div_iff₀ hdenom_pos hpos_rhs]
        have hnum : T - (j : ℝ) ≤ C * R ^ (d - 1) := by linarith [(abs_le.mp hTK_tr).2]
        have h1 := mul_le_mul_of_nonneg_right hnum (le_of_lt hpos_rhs)
        have h2 := mul_le_mul_of_nonneg_left hdenom_lb (show (0 : ℝ) ≤ 2 * C by positivity)
        have h3 : C * R ^ (d - 1) * ((seaDensity d 1 - seaDensity d (1 - δ)) * R) =
            2 * C * ((1 / 2) * (seaDensity d 1 - seaDensity d (1 - δ)) * R ^ d) := by
          rw [hRd_split]; ring
        linarith
      exact ⟨1 - δ, hτ_mem, hτ_abs, hΔ_le, Tτ, Kτ, α, hTτKτ, hTτ_tr, hKτ_kin,
        hα0, hα1, hα_eq, hα_le⟩
  obtain ⟨τ, hτ_mem, hτ_abs, hΔ_le, Tτ, Kτ, α, hTτKτ, hTτ_tr, hKτ_kin,
    hα0, hα1, hα_eq, hα_le⟩ := hconv
  set K'' := (1 - α) * K + α * Kτ
  have hach : Achieves Ω₁ (j : ℝ) K'' := by
    rw [← hα_eq]
    exact achieves_convex hTK hTτKτ hα0 hα1
  have hΩ₁_fin : volume Ω₁ ≠ ⊤ := by rw [hΩ₁_vol]; exact ENNReal.ofReal_ne_top
  have hΩ₁_ne : Ω₁.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty] at hΩ₁_vol
    have hpos : 0 < ENNReal.ofReal (R ^ d) := ENNReal.ofReal_pos.mpr (pow_pos hR_pos d)
    rw [← hΩ₁_vol] at hpos
    exact lt_irrefl 0 hpos
  have hsum_le : eigenvalueSum Ω₁ j ≤ K'' :=
    eigenvalueSum_le_of_achieves hd1 hΩ₁_open hΩ₁_ne hΩ₁_fin hach
  have hdecomp : K'' - (j : ℝ) + seaEnergy d 1 * R ^ d =
      (1 - α) * (seaEnergy d 1 * R ^ d - (T - K)) +
        α * (seaEnergy d 1 * R ^ d - (Tτ - Kτ)) := by
    rw [← hα_eq]
    dsimp only [K'']
    ring
  have hsPB_nonneg : 0 ≤ surfaceConst 1 d * (perimeter (unitBall d)).toReal + ξ := by
    have hs : 0 < surfaceConst 1 d := surfaceConst_pos hd le_rfl
    have hPB : 0 ≤ (perimeter (unitBall d)).toReal := ENNReal.toReal_nonneg
    positivity
  have hterm1 : (1 - α) * (seaEnergy d 1 * R ^ d - (T - K)) ≤
      (surfaceConst 1 d * (perimeter (unitBall d)).toReal + ξ) * R ^ (d - 1) := by
    calc (1 - α) * (seaEnergy d 1 * R ^ d - (T - K))
        ≤ (1 - α) * ((surfaceConst 1 d * (perimeter (unitBall d)).toReal + ξ) * R ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hTK_en (sub_nonneg.mpr hα1)
      _ ≤ 1 * ((surfaceConst 1 d * (perimeter (unitBall d)).toReal + ξ) * R ^ (d - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg hsPB_nonneg (pow_nonneg (le_of_lt hR_pos) _))
      _ = (surfaceConst 1 d * (perimeter (unitBall d)).toReal + ξ) * R ^ (d - 1) := one_mul _
  have hdiff_τ : seaEnergy d 1 * R ^ d - (Tτ - Kτ) ≤
      δ * |seaDensity d τ - seaDensity d 1| * R ^ d + 2 * C * R ^ (d - 1) := by
    have h1 := seaEnergy_sub_density_add_kinetic (d := d) hτ_mem.1
    rw [hτ_abs] at h1
    have h1' := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hR_pos) d)
    have h2 := (abs_le.mp hTτ_tr).1
    have h3 := (abs_le.mp hKτ_kin).2
    linarith [show (seaEnergy d 1 - seaDensity d τ + seaKinetic d τ) * R ^ d =
        seaEnergy d 1 * R ^ d - seaDensity d τ * R ^ d + seaKinetic d τ * R ^ d by ring]
  have hρτ_pos : 0 < |seaDensity d τ - seaDensity d 1| := lt_of_lt_of_le hΔ hΔ_le
  have hterm2 : α * (seaEnergy d 1 * R ^ d - (Tτ - Kτ)) ≤ 2 * ξ * R ^ (d - 1) := by
    have h4C2 : 4 * C ^ 2 / (|seaDensity d τ - seaDensity d 1| * R) ≤ ξ := by
      have h1 : 4 * C ^ 2 ≤ R * (Δ * ξ) := (div_le_iff₀ (mul_pos hΔ hξ)).mp hR_ge_4C2
      rw [div_le_iff₀ (mul_pos hρτ_pos hR_pos)]
      have h2 : Δ * ξ ≤ |seaDensity d τ - seaDensity d 1| * ξ :=
        mul_le_mul_of_nonneg_right hΔ_le (le_of_lt hξ)
      have h3 : R * (Δ * ξ) ≤ R * (|seaDensity d τ - seaDensity d 1| * ξ) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt hR_pos)
      linarith [show R * (|seaDensity d τ - seaDensity d 1| * ξ) =
          ξ * (|seaDensity d τ - seaDensity d 1| * R) by ring]
    have hAR : |seaDensity d τ - seaDensity d 1| * R ≠ 0 :=
      mul_ne_zero (ne_of_gt hρτ_pos) (ne_of_gt hR_pos)
    have hprod : (2 * C / (|seaDensity d τ - seaDensity d 1| * R)) *
        (δ * |seaDensity d τ - seaDensity d 1| * R ^ d + 2 * C * R ^ (d - 1)) =
        (2 * C * δ + 4 * C ^ 2 / (|seaDensity d τ - seaDensity d 1| * R)) * R ^ (d - 1) := by
      rw [hRd_split, mul_add]
      have h1 : (2 * C / (|seaDensity d τ - seaDensity d 1| * R)) *
          (δ * |seaDensity d τ - seaDensity d 1| * (R * R ^ (d - 1))) =
          2 * C * δ * R ^ (d - 1) := by
        rw [show δ * |seaDensity d τ - seaDensity d 1| * (R * R ^ (d - 1)) =
            (|seaDensity d τ - seaDensity d 1| * R) * (δ * R ^ (d - 1)) by ring,
          ← mul_assoc, div_mul_cancel₀ _ hAR]
        ring
      rw [h1]
      ring
    have hrhs_nn : 0 ≤ δ * |seaDensity d τ - seaDensity d 1| * R ^ d + 2 * C * R ^ (d - 1) := by
      positivity
    calc α * (seaEnergy d 1 * R ^ d - (Tτ - Kτ))
        ≤ α * (δ * |seaDensity d τ - seaDensity d 1| * R ^ d + 2 * C * R ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hdiff_τ hα0
      _ ≤ (2 * C / (|seaDensity d τ - seaDensity d 1| * R)) *
            (δ * |seaDensity d τ - seaDensity d 1| * R ^ d + 2 * C * R ^ (d - 1)) :=
          mul_le_mul_of_nonneg_right hα_le hrhs_nn
      _ = (2 * C * δ + 4 * C ^ 2 / (|seaDensity d τ - seaDensity d 1| * R)) * R ^ (d - 1) := hprod
      _ ≤ (ξ + ξ) * R ^ (d - 1) :=
          mul_le_mul_of_nonneg_right (add_le_add h2Cδ h4C2) (pow_nonneg (le_of_lt hR_pos) _)
      _ = 2 * ξ * R ^ (d - 1) := by ring
  set Ω := dilate R⁻¹ Ω₁
  have hΩ_open : IsOpen Ω := isOpen_dilate (inv_pos.mpr hR_pos) hΩ₁_open
  have hΩ_vol : volume Ω = 1 := by
    rw [volume_dilate (inv_pos.mpr hR_pos) Ω₁, hΩ₁_vol,
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (le_of_lt hR_pos)) d),
      ← mul_pow, inv_mul_cancel₀ (ne_of_gt hR_pos), one_pow, ENNReal.ofReal_one]
  have hΩ_sum : eigenvalueSum Ω j = lam * eigenvalueSum Ω₁ j := by
    rw [eigenvalueSum_dilate (inv_pos.mpr hR_pos) Ω₁ j, inv_inv, hR2]
  have hinf_le : infSum d j ≤ eigenvalueSum Ω j :=
    csInf_le (infSum_set_bddBelow j) ⟨Ω, hΩ_open, hΩ_vol, rfl⟩
  have hΩ₁_bound : eigenvalueSum Ω₁ j ≤
      ((j : ℝ) - seaEnergy d 1 * R ^ d) +
        (surfaceConst 1 d * (perimeter (unitBall d)).toReal + ε) * R ^ (d - 1) := by
    have hε3 : ξ + 2 * ξ = ε := by dsimp only [ξ]; ring
    linarith [show (surfaceConst 1 d * (perimeter (unitBall d)).toReal + ξ) * R ^ (d - 1) +
        2 * ξ * R ^ (d - 1) =
        (surfaceConst 1 d * (perimeter (unitBall d)).toReal + ε) * R ^ (d - 1) by
        rw [← hε3]; ring]
  have hfinal : lam * eigenvalueSum Ω₁ j ≤
      sumConst d * (j : ℝ) ^ (1 + 2 / (d : ℝ)) +
        (surfaceConst 1 d * (perimeter (unitBall d)).toReal + ε) *
          ((j : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ)) := by
    calc lam * eigenvalueSum Ω₁ j
        ≤ lam * (((j : ℝ) - seaEnergy d 1 * R ^ d) +
            (surfaceConst 1 d * (perimeter (unitBall d)).toReal + ε) * R ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hΩ₁_bound (le_of_lt hlam)
      _ = lam * ((j : ℝ) - seaEnergy d 1 * ((j : ℝ) / seaDensity d 1)) +
            (surfaceConst 1 d * (perimeter (unitBall d)).toReal + ε) *
              (lam * R ^ (d - 1)) := by rw [hRd_eq]; ring
      _ = sumConst d * (j : ℝ) ^ (1 + 2 / (d : ℝ)) +
            (surfaceConst 1 d * (perimeter (unitBall d)).toReal + ε) *
              ((j : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ)) := by
          rw [lam_mul_main_term hd1 hj, hlamR]
  linarith

/-- **Theorem 1.3**, first part: two terms of the asymptotics of the infimum `M_j`. -/
theorem infSum_asymptotics [NeZero d] (hd : 2 ≤ d) (hDG : DeGiorgiStructure d) (hiso : IsoperimetricInequality d) :
    (fun j : ℕ => infSum d j - (sumConst d * (j : ℝ) ^ (1 + 2 / (d : ℝ))
        + surfaceConst 1 d * (perimeter (unitBall d)).toReal * ((j : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ))))
      =o[atTop] fun j : ℕ => (j : ℝ) ^ (1 + 1 / (d : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hρ : 0 < seaDensity d 1 := seaDensity_pos (by omega)
  have hε : 0 < c * seaDensity d 1 ^ (1 + 1 / (d : ℝ)) := by positivity
  filter_upwards [infSum_lower hd hDG hiso hε, infSum_upper hd hε] with j hlo hhi
  have hdiv : ((j : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ)) =
      (j : ℝ) ^ (1 + 1 / (d : ℝ)) / seaDensity d 1 ^ (1 + 1 / (d : ℝ)) :=
    Real.div_rpow (Nat.cast_nonneg j) (le_of_lt hρ) _
  have hne : seaDensity d 1 ^ (1 + 1 / (d : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hρ _)
  have hmul : (c * seaDensity d 1 ^ (1 + 1 / (d : ℝ))) *
      ((j : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ)) =
      c * (j : ℝ) ^ (1 + 1 / (d : ℝ)) := by
    calc (c * seaDensity d 1 ^ (1 + 1 / (d : ℝ))) *
          ((j : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ))
        = (c * seaDensity d 1 ^ (1 + 1 / (d : ℝ))) *
            ((j : ℝ) ^ (1 + 1 / (d : ℝ)) / seaDensity d 1 ^ (1 + 1 / (d : ℝ))) := by rw [hdiv]
      _ = c * (seaDensity d 1 ^ (1 + 1 / (d : ℝ)) *
            ((j : ℝ) ^ (1 + 1 / (d : ℝ)) / seaDensity d 1 ^ (1 + 1 / (d : ℝ)))) := by ring
      _ = c * (j : ℝ) ^ (1 + 1 / (d : ℝ)) := by rw [mul_div_cancel₀ _ hne]
  rw [sub_mul, hmul] at hlo
  rw [add_mul, hmul] at hhi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg j) _),
    abs_le]
  constructor <;> linarith

/-- **Theorem 1.3**, second part: nearly optimal sets converge to a ball in measure and up to translations. -/
theorem nearly_optimal_sums [NeZero d] (hd : 2 ≤ d) (hDG : DeGiorgiStructure d) (hiso : IsoperimetricInequality d)
    (Ω : ℕ → Set (E d)) (hopen : ∀ j, IsOpen (Ω j)) (hvol : ∀ j, volume (Ω j) = 1)
    (hopt : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      eigenvalueSum (Ω j) j ≤ infSum d j + ε * (j : ℝ) ^ (1 + 1 / (d : ℝ))) :
    Tendsto (fun j => ⨅ y : E d, volume (symmDiff (Ω j) (translate (unitBall d) y))) atTop (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  have hρ : 0 < seaDensity d 1 := seaDensity_pos hd1
  let lam : ℕ → ℝ := fun n => (((n + 1 : ℕ) : ℝ) / seaDensity d 1) ^ (2 / (d : ℝ))
  let R : ℕ → ℝ := fun n => Real.sqrt (lam n)
  have hlam_pos : ∀ n, 0 < lam n := fun n => by
    have hn : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    exact Real.rpow_pos_of_pos (div_pos hn hρ) _
  have hR_pos : ∀ n, 0 < R n := fun n => Real.sqrt_pos.mpr (hlam_pos n)
  have hR_eq : ∀ n, R n = (((n + 1 : ℕ) : ℝ) / seaDensity d 1) ^ (1 / (d : ℝ)) := fun n => by
    have hn : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    exact sqrt_lam_eq_rpow (div_pos hn hρ)
  have hR_tendsto : Tendsto R atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / seaDensity d 1) ^ (1 / (d : ℝ)))
        atTop atTop :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_R hd1)
    exact h1.congr fun n => (hR_eq n).symm
  have hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      excess 1 (dilate (R n) (Ω (n + 1)))
        ≤ (surfaceConst 1 d * (perimeter (unitBall d)).toReal + ε) * R n ^ (d - 1) := by
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    have hε_opt : 0 < (ε / 2) / seaDensity d 1 ^ (1 + 1 / (d : ℝ)) := by positivity
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (infSum_upper hd hε2)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hopt _ hε_opt)
    refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ (n + 1) (by omega)
    have h2 := hN₂ (n + 1) (by omega)
    have hge : sumConst d * ((n + 1 : ℕ) : ℝ) ^ (1 + 2 / (d : ℝ)) +
        lam n * excess 1 (dilate (R n) (Ω (n + 1))) ≤ eigenvalueSum (Ω (n + 1)) (n + 1) :=
      eigenvalueSum_ge_excess hd1 (hopen (n + 1)) (hvol (n + 1)) (Nat.succ_pos n)
    have hn0 : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hx : 0 < ((n + 1 : ℕ) : ℝ) / seaDensity d 1 := div_pos hn0 hρ
    have hopt_term : ((ε / 2) / seaDensity d 1 ^ (1 + 1 / (d : ℝ))) *
        ((n + 1 : ℕ) : ℝ) ^ (1 + 1 / (d : ℝ)) =
        (ε / 2) * (((n + 1 : ℕ) : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ)) := by
      rw [Real.div_rpow (le_of_lt hn0) (le_of_lt hρ)]
      ring
    rw [hopt_term] at h2
    have hlamR : lam n * R n ^ (d - 1) =
        (((n + 1 : ℕ) : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ)) :=
      lam_mul_R_pow_sub_one hd1 hx
    have hcomb : lam n * excess 1 (dilate (R n) (Ω (n + 1))) ≤
        lam n * ((surfaceConst 1 d * (perimeter (unitBall d)).toReal + ε) * R n ^ (d - 1)) := by
      have hrhs : (surfaceConst 1 d * (perimeter (unitBall d)).toReal + ε / 2) *
          (((n + 1 : ℕ) : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ)) +
          (ε / 2) * (((n + 1 : ℕ) : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ)) =
          lam n * ((surfaceConst 1 d * (perimeter (unitBall d)).toReal + ε) * R n ^ (d - 1)) := by
        rw [← hlamR]
        ring
      linarith
    exact le_of_mul_le_mul_left hcomb (hlam_pos n)
  have hcomp := (compactness (γ := 1) hd le_rfl hDG hiso hR_tendsto hR_pos
    (fun n => hopen (n + 1)) (fun n => hvol (n + 1)) hlim).1
  exact (tendsto_add_atTop_iff_nat 1).mp hcomp

end OptimalBalls

end
