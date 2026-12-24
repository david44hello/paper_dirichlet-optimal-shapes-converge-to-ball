-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.LocalError

/-! # Lemma 2.2 of the paper on the scale `R` -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

private lemma qWeight_inv_smul_le {R : ℝ} (hR : 2 ≤ R) (q : E d) :
    qWeight (R⁻¹ • q) ≤
      (1 + (2 * Real.pi) ^ 2 + (2 * Real.pi) ^ 4) * ((Real.log 2)⁻¹ + 1) *
        (R ^ (-(2 : ℝ)) * Real.log R) * (1 + ‖q‖) ^ 4 := by
  have hR0 : 0 < R := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hlogR0 : 0 < Real.log R := lt_of_lt_of_le hlog2 hlogR
  have h1_le_log : 1 ≤ (Real.log 2)⁻¹ * Real.log R := by
    calc (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
      _ ≤ (Real.log 2)⁻¹ * Real.log R :=
          mul_le_mul_of_nonneg_left hlogR (inv_nonneg.mpr hlog2.le)
  have hRpow : R ^ (-(2 : ℝ)) = (R ^ 2)⁻¹ := by
    rw [Real.rpow_neg hR0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  let r : ℝ := 2 * Real.pi * ‖q‖
  have hr_nonneg : 0 ≤ r := by positivity
  have hnorm : ‖R⁻¹ • q‖ = R⁻¹ * ‖q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR0.le)]
  have hrR : 2 * Real.pi * ‖R⁻¹ • q‖ = r / R := by
    rw [hnorm]; simp only [r]; ring
  have hkin : kin (R⁻¹ • q) = (r / R) ^ 2 := by
    rw [kin, hrR]
  rcases eq_or_lt_of_le hr_nonneg with hr | hr
  · rw [qWeight, hkin, ← hr, zero_div, zero_pow (by norm_num : 2 ≠ 0),
      min_eq_left (by norm_num : (0 : ℝ) ≤ 1), zero_mul, hRpow]
    positivity
  · have hmin_pos : 0 < min (r / R) 1 := lt_min (div_pos hr hR0) one_pos
    have hmin_le : min (r / R) 1 ≤ 1 := min_le_right _ _
    have hlog_nonneg : 0 ≤ Real.log (1 / min (r / R) 1) :=
      Real.log_nonneg ((one_le_div hmin_pos).mpr hmin_le)
    have hq1 : qWeight (R⁻¹ • q) ≤
        (r / R) ^ 2 * (1 + Real.log (1 / min (r / R) 1) + (r / R) ^ 2) := by
      rw [qWeight, hkin, hrR]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have hlog_bound : r ^ 2 * Real.log (1 / min (r / R) 1) ≤ r ^ 2 * Real.log R + 1 := by
      rcases le_or_gt 1 (r / R) with h1 | h1
      · rw [min_eq_right h1, div_one, Real.log_one, mul_zero]
        positivity
      · rw [min_eq_left h1.le, show 1 / (r / R) = R / r by field_simp]
        rcases le_or_gt 1 r with h2 | h2
        · have hlr : 0 ≤ Real.log r := Real.log_nonneg h2
          rw [Real.log_div hR0.ne' hr.ne']
          nlinarith [sq_nonneg r]
        · have hinv : Real.log (R / r) = Real.log R + Real.log (1 / r) := by
            rw [show R / r = R * (1 / r) by ring,
              Real.log_mul hR0.ne' (one_div_pos.mpr hr).ne']
          have hlog_inv : Real.log (1 / r) ≤ 1 / r := by
            have := Real.log_le_sub_one_of_pos (one_div_pos.mpr hr)
            linarith
          have hr2 : r ^ 2 * Real.log (1 / r) ≤ r := by
            calc r ^ 2 * Real.log (1 / r) ≤ r ^ 2 * (1 / r) :=
                  mul_le_mul_of_nonneg_left hlog_inv (sq_nonneg r)
              _ = r := by rw [sq, mul_assoc, one_div, mul_inv_cancel₀ hr.ne', mul_one]
          rw [hinv]
          linarith
    have hr4R2 : r ^ 4 / R ^ 2 ≤ r ^ 4 :=
      div_le_self (by positivity) (by nlinarith : (1 : ℝ) ≤ R ^ 2)
    have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
    have h1p4 : 1 ≤ (1 + ‖q‖) ^ 4 := by
      have : (1 + ‖q‖) ^ 4 - 1 = 4 * ‖q‖ + 6 * ‖q‖ ^ 2 + 4 * ‖q‖ ^ 3 + ‖q‖ ^ 4 := by ring
      linarith [show 0 ≤ 4 * ‖q‖ + 6 * ‖q‖ ^ 2 + 4 * ‖q‖ ^ 3 + ‖q‖ ^ 4 by positivity]
    have h2p4 : ‖q‖ ^ 2 ≤ (1 + ‖q‖) ^ 4 := by
      have : (1 + ‖q‖) ^ 4 - ‖q‖ ^ 2 =
          1 + 4 * ‖q‖ + 5 * ‖q‖ ^ 2 + 4 * ‖q‖ ^ 3 + ‖q‖ ^ 4 := by ring
      linarith [show 0 ≤ 1 + 4 * ‖q‖ + 5 * ‖q‖ ^ 2 + 4 * ‖q‖ ^ 3 + ‖q‖ ^ 4 by positivity]
    have h4p4 : ‖q‖ ^ 4 ≤ (1 + ‖q‖) ^ 4 := by
      have : (1 + ‖q‖) ^ 4 - ‖q‖ ^ 4 = 1 + 4 * ‖q‖ + 6 * ‖q‖ ^ 2 + 4 * ‖q‖ ^ 3 := by ring
      linarith [show 0 ≤ 1 + 4 * ‖q‖ + 6 * ‖q‖ ^ 2 + 4 * ‖q‖ ^ 3 by positivity]
    let M : ℝ := 1 + (2 * Real.pi) ^ 2 + (2 * Real.pi) ^ 4
    have hr2_le : r ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + ‖q‖) ^ 4 := by
      rw [show r ^ 2 = (2 * Real.pi) ^ 2 * ‖q‖ ^ 2 by simp only [r]; ring]
      exact mul_le_mul_of_nonneg_left h2p4 (sq_nonneg _)
    have hr4_le : r ^ 4 ≤ (2 * Real.pi) ^ 4 * (1 + ‖q‖) ^ 4 := by
      rw [show r ^ 4 = (2 * Real.pi) ^ 4 * ‖q‖ ^ 4 by simp only [r]; ring]
      exact mul_le_mul_of_nonneg_left h4p4 (by positivity)
    have hMexp : M * (1 + ‖q‖) ^ 4 =
        (1 + ‖q‖) ^ 4 + (2 * Real.pi) ^ 2 * (1 + ‖q‖) ^ 4 + (2 * Real.pi) ^ 4 * (1 + ‖q‖) ^ 4 := by
      simp only [M]; ring
    have hsum_le : 1 + r ^ 2 + r ^ 4 ≤ M * (1 + ‖q‖) ^ 4 := by linarith
    have hr2_le_M : r ^ 2 ≤ M * (1 + ‖q‖) ^ 4 := by
      linarith [show 0 ≤ r ^ 4 by positivity]
    have hinner_le : r ^ 2 + r ^ 2 * Real.log (1 / min (r / R) 1) + r ^ 4 / R ^ 2 ≤
        M * ((Real.log 2)⁻¹ + 1) * Real.log R * (1 + ‖q‖) ^ 4 := by
      have h1 : 1 + r ^ 2 + r ^ 4 ≤ M * (1 + ‖q‖) ^ 4 * ((Real.log 2)⁻¹ * Real.log R) :=
        hsum_le.trans (le_mul_of_one_le_right (by positivity) h1_le_log)
      have h2 : r ^ 2 * Real.log R ≤ M * (1 + ‖q‖) ^ 4 * Real.log R :=
        mul_le_mul_of_nonneg_right hr2_le_M hlogR0.le
      have hfac_eq : M * (1 + ‖q‖) ^ 4 * ((Real.log 2)⁻¹ * Real.log R) +
          M * (1 + ‖q‖) ^ 4 * Real.log R =
          M * ((Real.log 2)⁻¹ + 1) * Real.log R * (1 + ‖q‖) ^ 4 := by ring
      linarith
    calc qWeight (R⁻¹ • q)
        ≤ (r / R) ^ 2 * (1 + Real.log (1 / min (r / R) 1) + (r / R) ^ 2) := hq1
      _ = (R ^ 2)⁻¹ * (r ^ 2 + r ^ 2 * Real.log (1 / min (r / R) 1) + r ^ 4 / R ^ 2) := by
          simp only [div_pow, div_eq_mul_inv]; ring
      _ ≤ (R ^ 2)⁻¹ * (M * ((Real.log 2)⁻¹ + 1) * Real.log R * (1 + ‖q‖) ^ 4) :=
          mul_le_mul_of_nonneg_left hinner_le (by positivity)
      _ = M * ((Real.log 2)⁻¹ + 1) * (R ^ (-(2 : ℝ)) * Real.log R) * (1 + ‖q‖) ^ 4 := by
          rw [hRpow]; ring

theorem qWeight_scaled (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (F : E d → ℂ) (A : ℝ), AEStronglyMeasurable F volume →
    (∀ q, ‖F q‖ ≤ A * (1 + ‖q‖) ^ (-((d : ℝ) + 5))) → ∀ R : ℝ, 2 ≤ R →
    ∫ q, ‖F q‖ * qWeight (R⁻¹ • q) ≤ C * A * (R ^ (-(2 : ℝ)) * Real.log R) := by
  let C0 : ℝ := (1 + (2 * Real.pi) ^ 2 + (2 * Real.pi) ^ 4) * ((Real.log 2)⁻¹ + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC0 : 0 < C0 := by positivity
  have hint : Integrable (fun q : E d => (1 + ‖q‖) ^ (-((d : ℝ) + 1))) :=
    integrable_one_add_norm (by simpa using lt_add_one (d : ℝ))
  let I : ℝ := ∫ q : E d, (1 + ‖q‖) ^ (-((d : ℝ) + 1))
  have hI : 0 ≤ I := integral_nonneg fun q => by positivity
  refine ⟨C0 * (I + 1), by positivity, fun F A _hFm hF R hR => ?_⟩
  have hA : 0 ≤ A := by
    have h0 := hF 0
    simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at h0
    exact (norm_nonneg (F 0)).trans h0
  have hR0 : 0 < R := by linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hfac : 0 ≤ C0 * A * (R ^ (-(2 : ℝ)) * Real.log R) := by positivity
  have hpt : ∀ q : E d, ‖F q‖ * qWeight (R⁻¹ • q) ≤
      (C0 * A * (R ^ (-(2 : ℝ)) * Real.log R)) * (1 + ‖q‖) ^ (-((d : ℝ) + 1)) := by
    intro q
    have h1q : 0 < 1 + ‖q‖ := by positivity
    have hpow : (1 + ‖q‖) ^ (-((d : ℝ) + 5)) * (1 + ‖q‖) ^ (4 : ℕ) =
        (1 + ‖q‖) ^ (-((d : ℝ) + 1)) := by
      rw [← Real.rpow_natCast (1 + ‖q‖) 4, ← Real.rpow_add h1q]
      congr 1; push_cast; ring
    calc ‖F q‖ * qWeight (R⁻¹ • q)
        ≤ (A * (1 + ‖q‖) ^ (-((d : ℝ) + 5))) *
            (C0 * (R ^ (-(2 : ℝ)) * Real.log R) * (1 + ‖q‖) ^ 4) :=
          mul_le_mul (hF q) (qWeight_inv_smul_le hR q) (qWeight_nonneg _) (by positivity)
      _ = (C0 * A * (R ^ (-(2 : ℝ)) * Real.log R)) *
            ((1 + ‖q‖) ^ (-((d : ℝ) + 5)) * (1 + ‖q‖) ^ (4 : ℕ)) := by ring
      _ = (C0 * A * (R ^ (-(2 : ℝ)) * Real.log R)) * (1 + ‖q‖) ^ (-((d : ℝ) + 1)) := by
          rw [hpow]
  calc ∫ q, ‖F q‖ * qWeight (R⁻¹ • q)
      ≤ ∫ q, (C0 * A * (R ^ (-(2 : ℝ)) * Real.log R)) * (1 + ‖q‖) ^ (-((d : ℝ) + 1)) :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun q => mul_nonneg (norm_nonneg _) (qWeight_nonneg _))
          (hint.const_mul _) (Eventually.of_forall hpt)
    _ = (C0 * A * (R ^ (-(2 : ℝ)) * Real.log R)) * I := integral_const_mul _ _
    _ ≤ (C0 * A * (R ^ (-(2 : ℝ)) * Real.log R)) * (I + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hfac
    _ = C0 * (I + 1) * A * (R ^ (-(2 : ℝ)) * Real.log R) := by ring

theorem fourier_dilate {R : ℝ} (hR : 0 < R) (f : E d → ℂ) (q : E d) :
    𝓕 (fun x => f (R⁻¹ • x)) q = (R ^ d : ℝ) * 𝓕 f (R • q) := by
  have hinner : ∀ x : E d, inner ℝ x q = inner ℝ (R⁻¹ • x) (R • q) := fun x => by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
  change ∫ x : E d, Real.fourierChar (-inner ℝ x q) • f (R⁻¹ • x) =
    (R ^ d : ℝ) * ∫ y : E d, Real.fourierChar (-inner ℝ y (R • q)) • f y
  have hsub : ∫ x : E d, Real.fourierChar (-inner ℝ (R⁻¹ • x) (R • q)) • f (R⁻¹ • x) =
      (R ^ d : ℝ) * ∫ y : E d, Real.fourierChar (-inner ℝ y (R • q)) • f y := by
    have h := Measure.integral_comp_smul (μ := volume)
      (fun y : E d => Real.fourierChar (-inner ℝ y (R • q)) • f y) R⁻¹
    simpa [inv_pow, abs_pow, abs_inv, abs_of_pos hR, Complex.real_smul] using h
  rw [← hsub]
  congr 1
  ext x
  rw [hinner x]

private lemma testFunctions_dilate {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d)))
    {R : ℝ} (hR : 0 < R) :
    (fun x : E d => u (R⁻¹ • x)) ∈ testFunctions (univ : Set (E d)) := by
  have hsmul : ContDiff ℝ ∞ (fun x : E d => R⁻¹ • x) := by
    have hclm : ⇑(R⁻¹ • ContinuousLinearMap.id ℝ (E d)) = fun x : E d => R⁻¹ • x := by
      funext x
      simp
    rw [← hclm]
    exact (R⁻¹ • ContinuousLinearMap.id ℝ (E d)).contDiff
  let e : E d ≃ₜ E d :=
    { toFun := fun x => R⁻¹ • x
      invFun := fun x => R • x
      left_inv := fun x => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      right_inv := fun x => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      continuous_toFun := continuous_const_smul R⁻¹
      continuous_invFun := continuous_const_smul R }
  exact ⟨hu.1.comp hsmul, hu.2.1.comp_homeomorph e, subset_univ _⟩

private lemma size_nonneg (Ω : Set (E d)) {ι : Type} [Fintype ι] (G : ι → E d → ℂ) :
    0 ≤ size Ω G := by
  unfold size mass energy gradSq
  refine add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun l _ => add_nonneg ?_ ?_)
  · exact integral_nonneg fun x => sq_nonneg _
  · exact integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma testFunction_continuous {u : E d → ℂ}
    (hu : u ∈ testFunctions (univ : Set (E d))) : Continuous u :=
  hu.1.continuous

private lemma testFunction_integrable {u : E d → ℂ}
    (hu : u ∈ testFunctions (univ : Set (E d))) : Integrable u :=
  (testFunction_continuous hu).integrable_of_hasCompactSupport hu.2.1

private lemma testFunction_memLp_two {u : E d → ℂ}
    (hu : u ∈ testFunctions (univ : Set (E d))) : MemLp u 2 := by
  have hu_cont : Continuous u := testFunction_continuous hu
  have hu_int : Integrable u := testFunction_integrable hu
  have hK : IsCompact (tsupport u) := hu.2.1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hu_cont.continuousOn
  have hsq_int : Integrable (fun x : E d => ‖u x‖ ^ 2) volume :=
    (hu_int.norm.const_mul C).mono' (hu_int.aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
        by_cases hx : x ∈ tsupport u
        · exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
        · have hux : u x = 0 := not_not.mp fun h => hx (subset_tsupport u h)
          simp [hux])
  exact (memLp_two_iff_integrable_sq_norm (μ := volume) hu_int.aestronglyMeasurable).2 hsq_int

private lemma aestronglyMeasurable_fourier_of_testFunction {u : E d → ℂ}
    (hu : u ∈ testFunctions (univ : Set (E d))) :
    AEStronglyMeasurable (𝓕 u : E d → ℂ) volume :=
  (plancherel (testFunction_integrable hu) (testFunction_memLp_two hu)).1.aestronglyMeasurable

private lemma integral_fourier_dilate_mul_qWeight (u : E d → ℂ) {R : ℝ} (hR : 0 < R) :
    ∫ q : E d, ‖𝓕 (fun x => u (R⁻¹ • x)) q‖ * qWeight q =
      ∫ p : E d, ‖𝓕 u p‖ * qWeight (R⁻¹ • p) := by
  have hdim : Module.finrank ℝ (E d) = d := by simp
  let g : E d → ℝ := fun p => ‖𝓕 u p‖ * qWeight (R⁻¹ • p)
  have h1 : ∀ q : E d, ‖𝓕 (fun x => u (R⁻¹ • x)) q‖ * qWeight q = R ^ d * g (R • q) := by
    intro q
    change ‖𝓕 (fun x => u (R⁻¹ • x)) q‖ * qWeight q =
      R ^ d * (‖𝓕 u (R • q)‖ * qWeight (R⁻¹ • (R • q)))
    rw [fourier_dilate hR u q, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos hR d), mul_assoc, inv_smul_smul₀ hR.ne']
  simp_rw [h1]
  rw [integral_const_mul]
  have hcomp : ∫ q : E d, g (R • q) = (R ^ d)⁻¹ * ∫ p : E d, g p := by
    rw [Measure.integral_comp_smul_of_nonneg (μ := volume) g R (hR := hR.le), hdim, smul_eq_mul]
  rw [hcomp, mul_inv_cancel_left₀ (pow_pos hR d).ne']

/-- The localization on the scale `R`, uniformly for all `f` with a bound on the decay of the Fourier transform. -/
theorem local_scaled (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ Ω : Set (E d), MeasurableSet Ω →
    volume Ω ≠ ⊤ → ∀ (ι : Type) [Fintype ι] (G : ι → E d → ℂ), IsBessel Ω G → ∀ (f : E d → ℝ) (A : ℝ),
    (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d)) →
    (∀ q, ‖𝓕 (fun x => (f x : ℂ)) q‖ ≤ A * (1 + ‖q‖) ^ (-((d : ℝ) + 5))) → ∀ R : ℝ, 2 ≤ R →
    |(∫ x, f (R⁻¹ • x) * locDens θ Ω G x) - localEnergy θ Ω G (fun x => f (R⁻¹ • x))|
      ≤ C * A * size Ω G * (R ^ (-(2 : ℝ)) * Real.log R) := by
  obtain ⟨C1, hC1, hloc⟩ := local_error hd
  obtain ⟨C2, hC2, hqw⟩ := qWeight_scaled (by omega : 1 ≤ d)
  refine ⟨C1 * C2, mul_pos hC1 hC2, fun θ hθ Ω hΩ hvol ι _ G hG f A hf hdecay R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hfR : (fun x => (f (R⁻¹ • x) : ℂ)) ∈ testFunctions (univ : Set (E d)) :=
    testFunctions_dilate hf hR0
  have hsize : 0 ≤ size Ω G := size_nonneg Ω G
  have hF_meas : AEStronglyMeasurable (𝓕 (fun x => (f x : ℂ)) : E d → ℂ) volume :=
    aestronglyMeasurable_fourier_of_testFunction hf
  have hint_eq : ∫ q, ‖𝓕 (fun x => (f (R⁻¹ • x) : ℂ)) q‖ * qWeight q =
      ∫ p, ‖𝓕 (fun x => (f x : ℂ)) p‖ * qWeight (R⁻¹ • p) :=
    integral_fourier_dilate_mul_qWeight (fun x => (f x : ℂ)) hR0
  calc |(∫ x, f (R⁻¹ • x) * locDens θ Ω G x) - localEnergy θ Ω G (fun x => f (R⁻¹ • x))|
      ≤ C1 * size Ω G * ∫ q, ‖𝓕 (fun x => (f (R⁻¹ • x) : ℂ)) q‖ * qWeight q :=
        hloc θ hθ Ω hΩ hvol ι G hG (fun x => f (R⁻¹ • x)) hfR
    _ = C1 * size Ω G * ∫ p, ‖𝓕 (fun x => (f x : ℂ)) p‖ * qWeight (R⁻¹ • p) := by rw [hint_eq]
    _ ≤ C1 * size Ω G * (C2 * A * (R ^ (-(2 : ℝ)) * Real.log R)) :=
        mul_le_mul_of_nonneg_left (hqw (𝓕 (fun x => (f x : ℂ))) A hF_meas hdecay R hR)
          (mul_nonneg hC1.le hsize)
    _ = C1 * C2 * A * size Ω G * (R ^ (-(2 : ℝ)) * Real.log R) := by ring

end OptimalBalls

end
