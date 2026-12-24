-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.VLower

/-! # Theorem 1.1: the remainder for all open sets -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-! ### Auxiliary lemmas -/

private lemma finrank_E (d : ℕ) : Module.finrank ℝ (E d) = d := by
  simp

private lemma pow_alg (n : ℕ) {a R : ℝ} (haR : a * R = 1) :
    (R ^ (n + 1) - 0 ^ (n + 1)) / ((n : ℝ) + 1)
      - a ^ 2 * ((R ^ (n + 2 + 1) - 0 ^ (n + 2 + 1)) / (((n + 2 : ℕ) : ℝ) + 1))
      = R ^ (n + 1) * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 3))) := by
  have e : a ^ 2 * R ^ (n + 2 + 1) = R ^ (n + 1) := by
    calc a ^ 2 * R ^ (n + 2 + 1) = (a * R) ^ 2 * R ^ (n + 1) := by ring
      _ = R ^ (n + 1) := by rw [haR, one_pow, one_mul]
  have e2 : (R ^ (n + 1) - 0 ^ (n + 1)) / ((n : ℝ) + 1)
      - a ^ 2 * ((R ^ (n + 2 + 1) - 0 ^ (n + 2 + 1)) / (((n + 2 : ℕ) : ℝ) + 1))
      = R ^ (n + 1) / ((n : ℝ) + 1) - a ^ 2 * R ^ (n + 2 + 1) / ((n : ℝ) + 3) := by
    rw [zero_pow (by omega : n + 1 ≠ 0), zero_pow (by omega : n + 2 + 1 ≠ 0)]
    push_cast
    ring
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 3 ≠ 0 := by positivity
  have h : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 3) = 2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
    rw [div_sub_div _ _ h1 h2]
    ring
  rw [e2, e, ← h]
  ring

private lemma final_alg (n : ℕ) (V Q : ℝ) :
    ((n + 1 : ℕ) : ℝ) * (V * (Q * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)))))
      = 2 / (((n + 1 : ℕ) : ℝ) + 2) * (Q * V) := by
  have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
  have h4 : ((n : ℝ) + 1) * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 3))) = 2 / ((n : ℝ) + 3) := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ h1]
  rw [hc, h3]
  calc ((n : ℝ) + 1) * (V * (Q * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)))))
      = ((n : ℝ) + 1) * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 3))) * (Q * V) := by ring
    _ = 2 / ((n : ℝ) + 3) * (Q * V) := by rw [h4]

private lemma pointwise_zero {a R y : ℝ} (n : ℕ) (ha : 0 < a) (haR : a * R = 1) (hy : R < y) :
    y ^ n * max (1 - (a * y) ^ 2) 0 = 0 := by
  have h1 : 1 < a * y := by
    have := mul_lt_mul_of_pos_left hy ha
    linarith
  rw [max_eq_right (by nlinarith), mul_zero]

private lemma pointwise_poly {a R y : ℝ} (n : ℕ) (ha : 0 < a) (haR : a * R = 1) (hy0 : 0 < y)
    (hy : y ≤ R) :
    y ^ n * max (1 - (a * y) ^ 2) 0 = y ^ n - a ^ 2 * y ^ (n + 2) := by
  have h1 : a * y ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hy ha.le
    linarith
  have h2 : 0 < a * y := mul_pos ha hy0
  rw [max_eq_left (by nlinarith)]
  ring

/-- The radial integral. -/
private lemma radial (n : ℕ) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (haR : a * R = 1) :
    ∫ y in Ioi (0 : ℝ), y ^ n * max (1 - (a * y) ^ 2) 0
      = R ^ (n + 1) * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 3))) := by
  have s1 : ∫ y in Ioi (0 : ℝ), y ^ n * max (1 - (a * y) ^ 2) 0
      = ∫ y in Ioc (0 : ℝ) R, y ^ n * max (1 - (a * y) ^ 2) 0 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro y hy
    have hy1 : R < y := lt_of_not_ge fun h => hy.2 ⟨hy.1, h⟩
    exact pointwise_zero n ha haR hy1
  have s2 : ∫ y in Ioc (0 : ℝ) R, y ^ n * max (1 - (a * y) ^ 2) 0
      = ∫ y in Ioc (0 : ℝ) R, (y ^ n - a ^ 2 * y ^ (n + 2)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    exact pointwise_poly n ha haR hy.1 hy.2
  have h7 : IntervalIntegrable (fun y : ℝ => y ^ n) volume 0 R :=
    (by fun_prop : Continuous fun y : ℝ => y ^ n).intervalIntegrable 0 R
  have h8 : IntervalIntegrable (fun y : ℝ => a ^ 2 * y ^ (n + 2)) volume 0 R :=
    (by fun_prop : Continuous fun y : ℝ => a ^ 2 * y ^ (n + 2)).intervalIntegrable 0 R
  have s3 : ∫ y in (0 : ℝ)..R, (y ^ n - a ^ 2 * y ^ (n + 2))
      = (R ^ (n + 1) - 0 ^ (n + 1)) / ((n : ℝ) + 1)
        - a ^ 2 * ((R ^ (n + 2 + 1) - 0 ^ (n + 2 + 1)) / (((n + 2 : ℕ) : ℝ) + 1)) := by
    rw [intervalIntegral.integral_sub h7 h8, intervalIntegral.integral_const_mul, integral_pow,
      integral_pow]
  rw [s1, s2, ← intervalIntegral.integral_of_le hR.le, s3]
  exact pow_alg n haR

private lemma seaDensity_eq (d : ℕ) :
    seaDensity d 1 = (1 / (2 * Real.pi)) ^ d * volume.real (Metric.ball (0 : E d) 1) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hR : 0 < 1 / (2 * Real.pi) := by positivity
  have hset : {ξ : E d | kin ξ < 1} = Metric.ball (0 : E d) (1 / (2 * Real.pi)) := by
    ext ξ
    have h0 : 0 ≤ 2 * Real.pi * ‖ξ‖ := mul_nonneg h2pi.le (norm_nonneg ξ)
    simp only [Set.mem_ofPred_eq, mem_ball_zero_iff, kin]
    rw [sq_lt_one_iff₀ h0, lt_div_iff₀ h2pi, mul_comm ‖ξ‖]
  unfold seaDensity
  rw [hset, measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume (0 : E d) hR,
    finrank_E d, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le d)]

theorem weylConst_one_eq (hd : 1 ≤ d) : weylConst 1 d = 2 / ((d : ℝ) + 2) * seaDensity d 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hR : 0 < 1 / (2 * Real.pi) := by positivity
  have haR : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := mul_one_div_cancel h2pi.ne'
  haveI : Nontrivial (E (n + 1)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_E]; omega)
  have h2 := integral_fun_norm_addHaar (volume : Measure (E (n + 1)))
    (fun r : ℝ => max (1 - (2 * Real.pi * r) ^ 2) 0)
  simp only [finrank_E, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel] at h2
  have h4 : weylConst 1 (n + 1) = ∫ x : E (n + 1), max (1 - (2 * Real.pi * ‖x‖) ^ 2) 0 := by
    unfold weylConst
    simp only [Real.rpow_one, kin]
  rw [h4]
  refine h2.trans ?_
  rw [radial n h2pi hR haR, seaDensity_eq]
  exact final_alg n _ _

theorem seaDensity_pos (hd : 1 ≤ d) : 0 < seaDensity d 1 := by
  have hR : 0 < 1 / (2 * Real.pi) := by positivity
  rw [seaDensity_eq, measureReal_def]
  exact mul_pos (pow_pos hR d)
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E d) one_pos).ne'
      measure_ball_lt_top.ne)

/-- The duality between sums of eigenvalues and Riesz means of order one. -/
theorem eigenvalueSum_ge {Ω : Set (E d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hvol : volume Ω ≠ ⊤)
    (j : ℕ) (lam : ℝ) : lam * j - rieszMean 1 Ω lam ≤ eigenvalueSum Ω j := by
  obtain ⟨N, hN⟩ := eigenvalue_large hd hΩ hne hvol lam
  have hnn : ∀ k : ℕ, 0 ≤ (max (lam - dirichletEigenvalue Ω k) 0) ^ (1 : ℝ) := by
    intro k
    rw [Real.rpow_one]
    exact le_max_right _ _
  have hs : Summable fun k : ℕ => (max (lam - dirichletEigenvalue Ω k) 0) ^ (1 : ℝ) := by
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro k hk
    have hk' : N ≤ k := by simpa using hk
    have := hN k hk'
    rw [Real.rpow_one, max_eq_right (by linarith)]
  have h1 := hs.sum_le_tsum (Finset.range j) (fun k _ => hnn k)
  have h2 : ∑ k ∈ Finset.range j, (lam - dirichletEigenvalue Ω k)
      ≤ ∑ k ∈ Finset.range j, (max (lam - dirichletEigenvalue Ω k) 0) ^ (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro k _
    rw [Real.rpow_one]
    exact le_max_left _ _
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  unfold eigenvalueSum
  rw [rieszMean_eq_tsum]
  linarith

/-- The first part of Theorem 1.1. -/
private lemma remainder_riesz {γ : ℝ} (hd : 1 ≤ d) (hγ : 1 ≤ γ) : ∃ c : ℝ, 0 < c ∧
    ∀ Ω : Set (E d), IsOpen Ω → Ω.Nonempty → volume Ω ≠ ⊤ →
      ∀ lam : ℝ, 0 < lam → rieszMean γ Ω lam ≤ weylConst γ d * lam ^ (γ + d / 2) * volume.real Ω
        - c * lam ^ γ * min (lam ^ ((d : ℝ) / 2) * volume.real Ω)
            ((lam ^ ((d : ℝ) / 2) * volume.real Ω) ^ (1 - 1 / (d : ℝ))) := by
  obtain ⟨c1, hc1, H1⟩ := excess_ge_vExc (d := d) hd hγ
  obtain ⟨c2, hc2, H2⟩ := vExc_lower (d := d) hd
  refine ⟨c1 * c2, mul_pos hc1 hc2, fun Ω hΩ hne hvol lam hlam => ?_⟩
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hDo : IsOpen (dilate (Real.sqrt lam) Ω) := isOpen_dilate hs hΩ
  have hDn : (dilate (Real.sqrt lam) Ω).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨Real.sqrt lam • x, ?_⟩
    have hx' : (Real.sqrt lam)⁻¹ • Real.sqrt lam • x ∈ Ω := by
      rw [inv_smul_smul₀ hs.ne']
      exact hx
    exact hx'
  have hDv : volume (dilate (Real.sqrt lam) Ω)
      = ENNReal.ofReal (Real.sqrt lam ^ d) * volume Ω := volume_dilate hs Ω
  have hDt : volume (dilate (Real.sqrt lam) Ω) ≠ ⊤ := by
    rw [hDv]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol
  have hpow : Real.sqrt lam ^ d = lam ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    congr 1
    ring
  have hDr : volume.real (dilate (Real.sqrt lam) Ω) = lam ^ ((d : ℝ) / 2) * volume.real Ω := by
    rw [measureReal_def, hDv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le d), hpow,
      measureReal_def]
  have h1 := H1 (dilate (Real.sqrt lam) Ω) hDo hDn hDt
  have h2 := H2 (dilate (Real.sqrt lam) Ω) hDo.measurableSet hDt
  have h3 := excess_scaling γ hlam Ω
  rw [hDr] at h2
  have h4 := (mul_le_mul_of_nonneg_left h2 hc1.le).trans h1
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hlam.le γ)
  linarith

/-- The algebra for the second part of Theorem 1.1. -/
private lemma sum_alg {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) {ρ v c' : ℝ} (hρ : 0 < ρ) (hv : 0 < v)
    (hc' : 0 < c') :
    ∃ lam : ℝ, 0 < lam ∧ ∀ S R : ℝ,
      R ≤ 2 / ((d : ℝ) + 2) * ρ * lam ^ ((1 : ℝ) + (d : ℝ) / 2) * v
        - c' * lam ^ (1 : ℝ) * min (lam ^ ((d : ℝ) / 2) * v)
            ((lam ^ ((d : ℝ) / 2) * v) ^ (1 - 1 / (d : ℝ))) →
      lam * (j : ℝ) - R ≤ S →
      v ^ (-(2 : ℝ) / d) * ((d : ℝ) / (d + 2) * ρ ^ (-(2 : ℝ) / d) * (j : ℝ) ^ (1 + 2 / (d : ℝ))
        + c' * (ρ ^ (-(2 : ℝ) / d) * min (1 / ρ) ((1 / ρ) ^ (1 - 1 / (d : ℝ))))
          * (j : ℝ) ^ (1 + 1 / (d : ℝ))) ≤ S := by
  have hd0 : (0 : ℝ) < d := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hdne : (d : ℝ) ≠ 0 := hd0.ne'
  have hdne2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < (j : ℝ) := by linarith
  have ht : 0 < (j : ℝ) * (1 / ρ) := by positivity
  have hρi : 0 < 1 / ρ := by positivity
  have hquot : 0 < (j : ℝ) * (1 / ρ) * v⁻¹ := mul_pos ht (inv_pos.2 hv)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = ((j : ℝ) * (1 / ρ) * v⁻¹) ^ ((2 : ℝ) / d) := ⟨_, rfl⟩
  have hl0 : 0 < lam := by rw [hlam]; exact Real.rpow_pos_of_pos hquot _
  have hneg : -(2 : ℝ) / d = -((2 : ℝ) / d) := by ring
  -- the value of `lam`
  have hlam' : lam = (j : ℝ) ^ ((2 : ℝ) / d) * ρ ^ (-(2 : ℝ) / d) * v ^ (-(2 : ℝ) / d) := by
    rw [hlam, Real.mul_rpow ht.le (inv_pos.2 hv).le, Real.mul_rpow hj0.le hρi.le, hneg,
      Real.rpow_neg hρ.le, Real.rpow_neg hv.le, one_div, Real.inv_rpow hρ.le, Real.inv_rpow hv.le]
  have hpow : lam ^ ((d : ℝ) / 2) = (j : ℝ) * (1 / ρ) * v⁻¹ := by
    rw [hlam, ← Real.rpow_mul hquot.le]
    have h1 : (2 : ℝ) / d * ((d : ℝ) / 2) = 1 := by field_simp
    rw [h1, Real.rpow_one]
  have hvol : lam ^ ((d : ℝ) / 2) * v = (j : ℝ) * (1 / ρ) := by
    rw [hpow, inv_mul_cancel_right₀ hv.ne']
  have hpow1 : lam ^ ((1 : ℝ) + (d : ℝ) / 2) * v = lam * ((j : ℝ) * (1 / ρ)) := by
    rw [Real.rpow_add hl0, Real.rpow_one, mul_assoc, hvol]
  have hJ2 : (j : ℝ) ^ (1 + 2 / (d : ℝ)) = (j : ℝ) * (j : ℝ) ^ ((2 : ℝ) / d) := by
    rw [Real.rpow_add hj0, Real.rpow_one]
  have hJ1 : (j : ℝ) ^ (1 + 1 / (d : ℝ))
      = (j : ℝ) ^ ((2 : ℝ) / d) * (j : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    rw [← Real.rpow_add hj0]
    congr 1
    ring
  have hJle : (j : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ (j : ℝ) := by
    apply Real.rpow_le_self_of_one_le hj1
    have : 0 ≤ 1 / (d : ℝ) := by positivity
    linarith
  have hJpos : 0 < (j : ℝ) ^ (1 - 1 / (d : ℝ)) := Real.rpow_pos_of_pos hj0 _
  have hmin : min (1 / ρ) ((1 / ρ) ^ (1 - 1 / (d : ℝ))) * (j : ℝ) ^ (1 - 1 / (d : ℝ))
      ≤ min ((j : ℝ) * (1 / ρ)) (((j : ℝ) * (1 / ρ)) ^ (1 - 1 / (d : ℝ))) := by
    apply le_min
    · calc min (1 / ρ) ((1 / ρ) ^ (1 - 1 / (d : ℝ))) * (j : ℝ) ^ (1 - 1 / (d : ℝ))
          ≤ 1 / ρ * (j : ℝ) ^ (1 - 1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hJpos.le
        _ ≤ 1 / ρ * (j : ℝ) := mul_le_mul_of_nonneg_left hJle hρi.le
        _ = (j : ℝ) * (1 / ρ) := mul_comm _ _
    · rw [Real.mul_rpow hj0.le hρi.le, mul_comm (min (1 / ρ) ((1 / ρ) ^ (1 - 1 / (d : ℝ))))]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hJpos.le
  refine ⟨lam, hl0, fun S R hR hS => ?_⟩
  rw [hvol, Real.rpow_one, mul_assoc (2 / ((d : ℝ) + 2) * ρ), hpow1] at hR
  have hmain := mul_le_mul_of_nonneg_left hmin (mul_pos hc' hl0).le
  have hW : 2 / ((d : ℝ) + 2) * ρ * (lam * ((j : ℝ) * (1 / ρ))) = 2 / ((d : ℝ) + 2) * (lam * j) := by
    calc 2 / ((d : ℝ) + 2) * ρ * (lam * ((j : ℝ) * (1 / ρ)))
        = 2 / ((d : ℝ) + 2) * (lam * j) * (ρ * (1 / ρ)) := by ring
      _ = 2 / ((d : ℝ) + 2) * (lam * j) := by rw [mul_one_div_cancel hρ.ne', mul_one]
  have hd2 : (d : ℝ) / (d + 2) = 1 - 2 / ((d : ℝ) + 2) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_self hdne2]
  have hsplit : lam * (j : ℝ) - 2 / ((d : ℝ) + 2) * (lam * j) = (d : ℝ) / (d + 2) * (lam * j) := by
    rw [hd2]
    ring
  have hlow : (d : ℝ) / (d + 2) * (lam * j)
      + c' * lam * (min (1 / ρ) ((1 / ρ) ^ (1 - 1 / (d : ℝ))) * (j : ℝ) ^ (1 - 1 / (d : ℝ))) ≤ S := by
    rw [hW] at hR
    linarith
  refine le_trans (le_of_eq ?_) hlow
  rw [hJ1, hJ2, hlam']
  ring

/-- **Theorem 1.1** (remainder for all open sets). -/
theorem remainder {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) : ∃ c : ℝ, 0 < c ∧
    ∀ Ω : Set (E d), IsOpen Ω → Ω.Nonempty → volume Ω ≠ ⊤ →
      (∀ lam : ℝ, 0 < lam → rieszMean γ Ω lam ≤ weylConst γ d * lam ^ (γ + d / 2) * volume.real Ω
        - c * lam ^ γ * min (lam ^ ((d : ℝ) / 2) * volume.real Ω)
            ((lam ^ ((d : ℝ) / 2) * volume.real Ω) ^ (1 - 1 / (d : ℝ)))) ∧
      (∀ j : ℕ, 1 ≤ j → volume.real Ω ^ (-(2 : ℝ) / d) *
        (sumConst d * (j : ℝ) ^ (1 + 2 / (d : ℝ)) + c * (j : ℝ) ^ (1 + 1 / (d : ℝ))) ≤ eigenvalueSum Ω j) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c1, hc1, H1⟩ := remainder_riesz (d := d) hd1 hγ
  obtain ⟨c2, hc2, H2⟩ := remainder_riesz (d := d) (γ := 1) hd1 le_rfl
  have hρ : 0 < seaDensity d 1 := seaDensity_pos hd1
  have hρi : 0 < 1 / seaDensity d 1 := one_div_pos.2 hρ
  obtain ⟨c3, hc3⟩ : ∃ c3 : ℝ, c3 = c2 * (seaDensity d 1 ^ (-(2 : ℝ) / d)
      * min (1 / seaDensity d 1) ((1 / seaDensity d 1) ^ (1 - 1 / (d : ℝ)))) := ⟨_, rfl⟩
  have hc3pos : 0 < c3 := by
    rw [hc3]
    exact mul_pos hc2 (mul_pos (Real.rpow_pos_of_pos hρ _)
      (lt_min hρi (Real.rpow_pos_of_pos hρi _)))
  refine ⟨min c1 c3, lt_min hc1 hc3pos, fun Ω hΩ hne hvol => ⟨fun lam hlam => ?_, fun j hj => ?_⟩⟩
  · have h := H1 Ω hΩ hne hvol lam hlam
    have hX : 0 ≤ lam ^ ((d : ℝ) / 2) * volume.real Ω :=
      mul_nonneg (Real.rpow_nonneg hlam.le _) measureReal_nonneg
    have hM : 0 ≤ min (lam ^ ((d : ℝ) / 2) * volume.real Ω)
        ((lam ^ ((d : ℝ) / 2) * volume.real Ω) ^ (1 - 1 / (d : ℝ))) :=
      le_min hX (Real.rpow_nonneg hX _)
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left c1 c3) (Real.rpow_nonneg hlam.le γ)) hM
    linarith
  · have hv : 0 < volume.real Ω := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (hΩ.measure_pos volume hne).ne' hvol
    obtain ⟨lam, hl, HH⟩ := sum_alg (d := d) hd1 hj hρ hv hc2
    have hR := H2 Ω hΩ hne hvol lam hl
    rw [weylConst_one_eq hd1] at hR
    have h := HH (eigenvalueSum Ω j) (rieszMean 1 Ω lam) hR
      (eigenvalueSum_ge hd1 hΩ hne hvol j lam)
    rw [← hc3] at h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hv.le _)) h
    unfold sumConst
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_right c1 c3)
      (Real.rpow_nonneg (Nat.cast_nonneg j) _))

end OptimalBalls

end
