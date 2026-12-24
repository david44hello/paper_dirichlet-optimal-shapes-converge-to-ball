-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Local

/-! # The density of the excess is nonnegative and its integral is the excess -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

private lemma circle_smul_eq_mul (c : Circle) (z : ℂ) : c • z = (c : ℂ) * z := rfl

private lemma norm_circle_coe (c : Circle) : ‖(c : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp c.2

private lemma fourier_apply_eq (f : E d → ℂ) (w : E d) :
    𝓕 f w = ∫ v, Real.fourierChar (-inner ℝ v w) • f v := by
  first | rfl | simp [FourierTransform.fourier, VectorFourier.fourierIntegral]

private lemma fourierInv_apply_eq (f : E d → ℂ) (w : E d) :
    𝓕⁻ f w = ∫ v, Real.fourierChar (inner ℝ v w) • f v := by
  first | rfl | simp [FourierTransformInv.fourierInv, FourierTransform.fourier,
    VectorFourier.fourierIntegral]

private lemma measurePreserving_sub_right_vol (y : E d) :
    MeasurePreserving (fun x : E d => x - y) volume volume := by
  have h : (fun x : E d => x - y) = (· + -y) := by
    ext x
    simp [sub_eq_add_neg]
  rw [h]
  exact measurePreserving_add_right volume (-y)

private lemma integral_sub_right_vol (f : E d → ℝ) (y : E d) :
    (∫ x, f (x - y)) = ∫ z, f z := by
  have h : (fun x : E d => f (x - y)) = fun x => f (Homeomorph.addRight (-y) x) := by
    ext x
    simp [sub_eq_add_neg]
  rw [h]
  exact (measurePreserving_add_right volume (-y)).integral_comp
    (Homeomorph.addRight (-y)).measurableEmbedding f

private lemma testFunctions_mono {Ω₁ Ω₂ : Set (E d)} (h : Ω₁ ⊆ Ω₂) {u : E d → ℂ}
    (hu : u ∈ testFunctions Ω₁) : u ∈ testFunctions Ω₂ :=
  ⟨hu.1, hu.2.1, hu.2.2.trans h⟩

private lemma continuous_kin : Continuous (kin (d := d)) :=
  (continuous_const.mul continuous_norm).pow 2

private lemma continuous_gPlus (θ : ℝ) : Continuous (gPlus (d := d) θ) :=
  Real.continuous_sqrt.comp ((continuous_kin.sub continuous_const).max continuous_const)

private lemma continuous_gMinus (θ : ℝ) : Continuous (gMinus (d := d) θ) :=
  Real.continuous_sqrt.comp ((continuous_const.sub continuous_kin).max continuous_const)

private lemma hasCompactSupport_gMinus (θ : ℝ) : HasCompactSupport (gMinus (d := d) θ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E d) (max θ 0 + 1)) ?_
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hle
  have hlt : max θ 0 + 1 < ‖ξ‖ := lt_of_not_ge hle
  have h1 : (1 : ℝ) ≤ ‖ξ‖ := by linarith [le_max_right θ 0]
  have h2 : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith [Real.pi_gt_three]
  have hkin : θ ≤ kin ξ := by
    unfold kin
    have h3 : ‖ξ‖ ≤ (2 * Real.pi * ‖ξ‖) ^ 2 := by nlinarith
    linarith [le_max_left θ 0]
  have hzero : gMinus θ ξ = 0 := by
    unfold gMinus
    rw [max_eq_right (sub_nonpos.mpr hkin), Real.sqrt_zero]
  exact hξ hzero

private lemma integrable_gMinus (θ : ℝ) : Integrable (gMinus (d := d) θ) :=
  (continuous_gMinus θ).integrable_of_hasCompactSupport (hasCompactSupport_gMinus θ)

private lemma memLp_two_of_continuous_hasCompactSupport {f : E d → ℂ}
    (hf : Continuous f) (hcf : HasCompactSupport f) : MemLp f 2 := by
  have hcont : Continuous (fun x => ‖f x‖ ^ 2) := hf.norm.pow 2
  have hsupp : HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hcf fun x hx =>
      subset_tsupport f fun h0 => hx (by simp [h0])
  have hint : Integrable (fun x => ‖f x‖ ^ 2) :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hmeas : AEStronglyMeasurable f := hf.aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hmeas).2 hint

private lemma gMinus_ofReal_integrable (θ : ℝ) :
    Integrable (fun ξ : E d => (gMinus θ ξ : ℂ)) :=
  (Complex.continuous_ofReal.comp (continuous_gMinus θ)).integrable_of_hasCompactSupport
    ((hasCompactSupport_gMinus θ).comp_left Complex.ofReal_zero)

private lemma gMinus_ofReal_memLp (θ : ℝ) :
    MemLp (fun ξ : E d => (gMinus θ ξ : ℂ)) 2 :=
  memLp_two_of_continuous_hasCompactSupport
    (Complex.continuous_ofReal.comp (continuous_gMinus θ))
    ((hasCompactSupport_gMinus θ).comp_left Complex.ofReal_zero)

private lemma continuous_fourierInv_of_integrable {f : E d → ℂ} (hf : Integrable f) :
    Continuous (𝓕⁻ f) := by
  have hEq : 𝓕⁻ f = fun w => ∫ v, ((Real.fourierChar (inner ℝ v w) : Circle) : ℂ) * f v := by
    ext w
    rw [fourierInv_apply_eq]
    simp_rw [circle_smul_eq_mul]
  rw [hEq]
  refine continuous_of_dominated (bound := fun v => ‖f v‖) ?_ ?_ hf.norm ?_
  · intro w
    have hcont : Continuous fun v : E d => ((Real.fourierChar (inner ℝ v w) : Circle) : ℂ) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
    exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro w
    filter_upwards with v
    rw [norm_mul, norm_circle_coe, one_mul]
  · filter_upwards with v
    exact (continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))).mul continuous_const

private lemma filt_eq_conv {g : E d → ℝ} (hg_cont : Continuous g) (hg_int : Integrable g)
    {u : E d → ℂ} (hu_cont : Continuous u) (hu_int : Integrable u) (x : E d) :
    filt g u x = ∫ y, u y * 𝓕⁻ (fun ξ => (g ξ : ℂ)) (x - y) := by
  let F : E d → E d → ℂ := fun ξ y =>
    ((Real.fourierChar (inner ℝ ξ (x - y)) : Circle) : ℂ) * ((g ξ : ℂ) * u y)
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun p : E d × E d =>
        ((Real.fourierChar (inner ℝ p.1 (x - p.2)) : Circle) : ℂ) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_fst.inner (continuous_const.sub continuous_snd)))
    have h2 : Continuous fun p : E d × E d => (g p.1 : ℂ) * u p.2 :=
      (Complex.continuous_ofReal.comp (hg_cont.comp continuous_fst)).mul (hu_cont.comp continuous_snd)
    exact h1.mul h2
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (hg_int.norm.mul_prod hu_int.norm).mono' hF_cont.aestronglyMeasurable ?_
    filter_upwards with p
    simp only [Function.uncurry, F, norm_mul, norm_circle_coe, one_mul, Complex.norm_real]
    exact le_rfl
  have hL : filt g u x = ∫ ξ, ∫ y, F ξ y := by
    unfold filt
    rw [fourierInv_apply_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [fourier_apply_eq, circle_smul_eq_mul]
    simp_rw [circle_smul_eq_mul]
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hcomm : inner ℝ ξ y = inner ℝ y ξ := real_inner_comm _ _
    have hinner : inner ℝ ξ (x - y) = inner ℝ ξ x + -inner ℝ y ξ := by
      rw [inner_sub_right, sub_eq_add_neg, hcomm]
    have hchar : ((Real.fourierChar (inner ℝ ξ (x - y)) : Circle) : ℂ) =
        ((Real.fourierChar (inner ℝ ξ x) : Circle) : ℂ) *
          ((Real.fourierChar (-inner ℝ y ξ) : Circle) : ℂ) := by
      rw [hinner, AddChar.map_add_eq_mul]
      simp
    simp only [F]
    rw [hchar]
    ring
  have hR : (∫ y, u y * 𝓕⁻ (fun ξ => (g ξ : ℂ)) (x - y)) = ∫ y, ∫ ξ, F ξ y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [fourierInv_apply_eq]
    simp_rw [circle_smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    simp only [F]
    ring
  rw [hL, hR, integral_integral_swap hF_int]

private lemma gPlus_le_linear (θ : ℝ) (ξ : E d) :
    gPlus θ ξ ≤ (2 * Real.pi + Real.sqrt |θ|) * (1 + ‖ξ‖) := by
  have hsq : max (kin ξ - θ) 0 ≤ (2 * Real.pi * ‖ξ‖ + Real.sqrt |θ|) ^ 2 := by
    have h1 : kin ξ + |θ| ≤ (2 * Real.pi * ‖ξ‖ + Real.sqrt |θ|) ^ 2 := by
      unfold kin
      have hsqrt : Real.sqrt |θ| ^ 2 = |θ| := Real.sq_sqrt (abs_nonneg θ)
      have hcross : 0 ≤ 2 * (2 * Real.pi * ‖ξ‖) * Real.sqrt |θ| := by positivity
      nlinarith
    have h2 : max (kin ξ - θ) 0 ≤ kin ξ + |θ| := by
      refine max_le ?_ ?_
      · linarith [neg_le_abs θ]
      · have : 0 ≤ kin ξ := sq_nonneg _
        linarith [abs_nonneg θ]
    linarith
  have hle1 : gPlus θ ξ ≤ 2 * Real.pi * ‖ξ‖ + Real.sqrt |θ| := by
    unfold gPlus
    calc Real.sqrt (max (kin ξ - θ) 0)
        ≤ Real.sqrt ((2 * Real.pi * ‖ξ‖ + Real.sqrt |θ|) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * Real.pi * ‖ξ‖ + Real.sqrt |θ| := Real.sqrt_sq (by positivity)
  nlinarith [Real.pi_pos, Real.sqrt_nonneg |θ|, norm_nonneg ξ]

private lemma gPlus_sq_sub_gMinus_sq (θ : ℝ) (ξ : E d) :
    gPlus θ ξ ^ 2 - gMinus θ ξ ^ 2 = kin ξ - θ := by
  unfold gPlus gMinus
  rw [Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt (le_max_right _ _)]
  rcases le_total (kin ξ) θ with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

private lemma filt_gPlus_spec (hd : 1 ≤ d) {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d)))
    (θ : ℝ) :
    Integrable (fun x => ‖filt (gPlus θ) u x‖ ^ 2) ∧
    Integrable (fun ξ => gPlus θ ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2) ∧
    ∫ x, ‖filt (gPlus θ) u x‖ ^ 2 = ∫ ξ, gPlus θ ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
  haveI : Nontrivial (E d) := ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, by
    intro h
    have := congr_arg (fun v : E d => v ⟨0, by omega⟩) h
    simp at this⟩⟩
  have hu_cont : Continuous u := hu.1.continuous
  have hu_int : Integrable u := hu_cont.integrable_of_hasCompactSupport hu.2.1
  have hu_l2 : MemLp u 2 := memLp_two_of_continuous_hasCompactSupport hu_cont hu.2.1
  have hFu_meas : AEStronglyMeasurable (𝓕 u) := (plancherel hu_int hu_l2).1.aestronglyMeasurable
  let f : E d → ℂ := fun ξ => (gPlus θ ξ : ℂ) * 𝓕 u ξ
  have hf_meas : AEStronglyMeasurable f :=
    (Complex.continuous_ofReal.comp (continuous_gPlus θ)).aestronglyMeasurable.mul hFu_meas
  have hnorm_sq_eq : ∀ ξ, ‖f ξ‖ ^ 2 = gPlus θ ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
    intro ξ
    simp only [f, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hf_sq_int : Integrable (fun ξ => gPlus θ ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2) := by
    have hmaj : Integrable (fun ξ => kin ξ * ‖𝓕 u ξ‖ ^ 2 + |θ| * ‖𝓕 u ξ‖ ^ 2) :=
      (energy_eq hu).1.add ((mass_eq hu).1.const_mul |θ|)
    have hmeas : AEStronglyMeasurable (fun ξ => gPlus θ ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2) :=
      ((continuous_gPlus θ).pow 2).aestronglyMeasurable.mul
        ((continuous_pow 2).comp_aestronglyMeasurable hFu_meas.norm)
    refine hmaj.mono' hmeas (Eventually.of_forall fun ξ => ?_)
    have hnonneg : 0 ≤ gPlus θ ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hg_sq : gPlus θ ξ ^ 2 ≤ kin ξ + |θ| := by
      unfold gPlus
      rw [Real.sq_sqrt (le_max_right _ _)]
      refine max_le ?_ ?_
      · linarith [neg_le_abs θ]
      · have : 0 ≤ kin ξ := sq_nonneg _
        linarith [abs_nonneg θ]
    nlinarith [sq_nonneg ‖𝓕 u ξ‖]
  have hf_l2 : MemLp f 2 := by
    refine (memLp_two_iff_integrable_sq_norm hf_meas).2 ?_
    convert hf_sq_int using 1
    ext ξ
    exact hnorm_sq_eq ξ
  have hf_int : Integrable f := by
    obtain ⟨C, hC⟩ := fourier_decay hu (d + 2)
    let C' : ℝ := max C 0
    have hC'_nonneg : 0 ≤ C' := le_max_right C 0
    have hpow : Integrable (fun ξ : E d => (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ))) := by
      apply integrable_one_add_norm
      rw [finrank_euclideanSpace_fin]
      push_cast
      linarith
    have hmaj : Integrable (fun ξ : E d =>
        ((2 * Real.pi + Real.sqrt |θ|) * C') * (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
      hpow.const_mul _
    refine hmaj.mono' hf_meas (Eventually.of_forall fun ξ => ?_)
    have ha : 0 < 1 + ‖ξ‖ := by positivity
    have hg_nonneg : 0 ≤ gPlus θ ξ := Real.sqrt_nonneg _
    have hg_le : gPlus θ ξ ≤ (2 * Real.pi + Real.sqrt |θ|) * (1 + ‖ξ‖) := gPlus_le_linear θ ξ
    have hFu_le : ‖𝓕 u ξ‖ ≤ C' * (1 + ‖ξ‖) ^ (-((d + 2 : ℕ) : ℝ)) := by
      calc ‖𝓕 u ξ‖
          ≤ C * (1 + ‖ξ‖) ^ (-((d + 2 : ℕ) : ℝ)) := hC ξ
        _ ≤ C' * (1 + ‖ξ‖) ^ (-((d + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg ha.le _)
    have hrpow : (1 + ‖ξ‖) * (1 + ‖ξ‖) ^ (-((d + 2 : ℕ) : ℝ)) =
        (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
      calc (1 + ‖ξ‖) * (1 + ‖ξ‖) ^ (-((d + 2 : ℕ) : ℝ))
          = (1 + ‖ξ‖) ^ (1 : ℝ) * (1 + ‖ξ‖) ^ (-((d + 2 : ℕ) : ℝ)) := by rw [Real.rpow_one]
        _ = (1 + ‖ξ‖) ^ ((1 : ℝ) + -((d + 2 : ℕ) : ℝ)) := (Real.rpow_add ha _ _).symm
        _ = (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ)) := by congr 1; push_cast; ring
    calc ‖f ξ‖
        = ‖(gPlus θ ξ : ℂ)‖ * ‖𝓕 u ξ‖ := norm_mul _ _
      _ = gPlus θ ξ * ‖𝓕 u ξ‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hg_nonneg]
      _ ≤ ((2 * Real.pi + Real.sqrt |θ|) * (1 + ‖ξ‖)) * (C' * (1 + ‖ξ‖) ^ (-((d + 2 : ℕ) : ℝ))) :=
        mul_le_mul hg_le hFu_le (norm_nonneg _) (by positivity)
      _ = ((2 * Real.pi + Real.sqrt |θ|) * C') * ((1 + ‖ξ‖) * (1 + ‖ξ‖) ^ (-((d + 2 : ℕ) : ℝ))) := by
        ring
      _ = ((2 * Real.pi + Real.sqrt |θ|) * C') * (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
        rw [hrpow]
  have hpl := plancherel_inv hf_int hf_l2
  refine ⟨(memLp_two_iff_integrable_sq_norm hpl.1.aestronglyMeasurable).1 hpl.1, hf_sq_int, ?_⟩
  change ∫ x, ‖𝓕⁻ f x‖ ^ 2 = _
  rw [hpl.2]
  exact integral_congr_ae (Eventually.of_forall hnorm_sq_eq)

private lemma filt_gMinus_spec {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) (θ : ℝ) :
    Integrable (fun x => ‖filt (gMinus θ) u x‖ ^ 2) ∧
    Integrable (fun ξ => gMinus θ ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2) ∧
    ∫ x, ‖filt (gMinus θ) u x‖ ^ 2 = ∫ ξ, gMinus θ ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
  have hu_cont : Continuous u := hu.1.continuous
  have hu_int : Integrable u := hu_cont.integrable_of_hasCompactSupport hu.2.1
  have hu_l2 : MemLp u 2 := memLp_two_of_continuous_hasCompactSupport hu_cont hu.2.1
  have hFu_meas : AEStronglyMeasurable (𝓕 u) := (plancherel hu_int hu_l2).1.aestronglyMeasurable
  let f : E d → ℂ := fun ξ => (gMinus θ ξ : ℂ) * 𝓕 u ξ
  have hf_meas : AEStronglyMeasurable f :=
    (Complex.continuous_ofReal.comp (continuous_gMinus θ)).aestronglyMeasurable.mul hFu_meas
  have hnorm_sq_eq : ∀ ξ, ‖f ξ‖ ^ 2 = gMinus θ ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
    intro ξ
    simp only [f, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hf_sq_int : Integrable (fun ξ => gMinus θ ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2) := by
    have hmaj : Integrable (fun ξ => max θ 0 * ‖𝓕 u ξ‖ ^ 2) :=
      (mass_eq hu).1.const_mul (max θ 0)
    have hmeas : AEStronglyMeasurable (fun ξ => gMinus θ ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2) :=
      ((continuous_gMinus θ).pow 2).aestronglyMeasurable.mul
        ((continuous_pow 2).comp_aestronglyMeasurable hFu_meas.norm)
    refine hmaj.mono' hmeas (Eventually.of_forall fun ξ => ?_)
    have hnonneg : 0 ≤ gMinus θ ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hg_sq : gMinus θ ξ ^ 2 ≤ max θ 0 := by
      unfold gMinus
      rw [Real.sq_sqrt (le_max_right _ _)]
      refine max_le ?_ (le_max_right θ 0)
      have : 0 ≤ kin ξ := sq_nonneg _
      linarith [le_max_left θ 0]
    exact mul_le_mul_of_nonneg_right hg_sq (sq_nonneg _)
  have hf_l2 : MemLp f 2 := by
    refine (memLp_two_iff_integrable_sq_norm hf_meas).2 ?_
    convert hf_sq_int using 1
    ext ξ
    exact hnorm_sq_eq ξ
  have hf_int : Integrable f := by
    obtain ⟨C, hC⟩ := fourier_decay hu 0
    let C' : ℝ := max C 0
    have hmaj : Integrable (fun ξ : E d => C' * gMinus θ ξ) :=
      (integrable_gMinus θ).const_mul C'
    refine hmaj.mono' hf_meas (Eventually.of_forall fun ξ => ?_)
    have hg_nonneg : 0 ≤ gMinus θ ξ := Real.sqrt_nonneg _
    have hFu_le : ‖𝓕 u ξ‖ ≤ C' := by
      have h0 := hC ξ
      simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h0
      exact h0.trans (le_max_left C 0)
    calc ‖f ξ‖
        = ‖(gMinus θ ξ : ℂ)‖ * ‖𝓕 u ξ‖ := norm_mul _ _
      _ = gMinus θ ξ * ‖𝓕 u ξ‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hg_nonneg]
      _ ≤ gMinus θ ξ * C' := mul_le_mul_of_nonneg_left hFu_le hg_nonneg
      _ = C' * gMinus θ ξ := mul_comm _ _
  have hpl := plancherel_inv hf_int hf_l2
  refine ⟨(memLp_two_iff_integrable_sq_norm hpl.1.aestronglyMeasurable).1 hpl.1, hf_sq_int, ?_⟩
  change ∫ x, ‖𝓕⁻ f x‖ ^ 2 = _
  rw [hpl.2]
  exact integral_congr_ae (Eventually.of_forall hnorm_sq_eq)

private lemma seaTerm_spec {Ω : Set (E d)} (hvol : volume Ω ≠ ⊤) (θ : ℝ) :
    Integrable (fun x => ∫ y in Ω, ‖𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ)) (x - y)‖ ^ 2) ∧
    ∫ x, ∫ y in Ω, ‖𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ)) (x - y)‖ ^ 2 =
      seaEnergy d θ * volume.real Ω := by
  let gHat : E d → ℂ := 𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ))
  have hgHat_cont : Continuous gHat :=
    continuous_fourierInv_of_integrable (gMinus_ofReal_integrable (d := d) θ)
  have hpl := plancherel_inv (gMinus_ofReal_integrable (d := d) θ) (gMinus_ofReal_memLp (d := d) θ)
  have hgHat_sq_int : Integrable (fun z => ‖gHat z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hpl.1.aestronglyMeasurable).1 hpl.1
  have hgHat_sq_eq : (∫ z, ‖gHat z‖ ^ 2) = seaEnergy d θ := by
    rw [hpl.2]
    unfold seaEnergy
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold gMinus
    exact Real.sq_sqrt (le_max_right _ _)
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hvol⟩
  let F : E d → E d → ℝ := fun x y => ‖gHat (x - y)‖ ^ 2
  have hF_cont : Continuous (Function.uncurry F) :=
    (hgHat_cont.comp (continuous_fst.sub continuous_snd)).norm.pow 2
  have hF_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict Ω)) := by
    rw [integrable_prod_iff' hF_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y =>
      memLp_one_iff_integrable.1
        ((memLp_one_iff_integrable.2 hgHat_sq_int).comp_measurePreserving
          (measurePreserving_sub_right_vol y)), ?_⟩
    have hconst : (fun y : E d => ∫ x, ‖Function.uncurry F (x, y)‖) = fun _ => seaEnergy d θ := by
      ext y
      have hnorm : (fun x => ‖‖gHat (x - y)‖ ^ 2‖) = fun x => ‖gHat (x - y)‖ ^ 2 := by
        ext x
        exact Real.norm_of_nonneg (sq_nonneg _)
      change (∫ x, ‖‖gHat (x - y)‖ ^ 2‖) = _
      rw [hnorm, integral_sub_right_vol (fun z => ‖gHat z‖ ^ 2) y, hgHat_sq_eq]
    rw [hconst]
    exact integrable_const (seaEnergy d θ)
  refine ⟨hF_int.integral_prod_left, ?_⟩
  change ∫ x, ∫ y in Ω, F x y = _
  rw [integral_integral_swap hF_int]
  have hinner : (fun y : E d => ∫ x, F x y) = fun _ => seaEnergy d θ := by
    ext y
    change (∫ x, ‖gHat (x - y)‖ ^ 2) = _
    rw [integral_sub_right_vol (fun z => ‖gHat z‖ ^ 2) y, hgHat_sq_eq]
  rw [hinner, setIntegral_const, smul_eq_mul, mul_comm]

theorem locDens_nonneg {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {ι : Type} [Fintype ι]
    {G : ι → E d → ℂ} (hG : IsBessel Ω G) (θ : ℝ) (x : E d) : 0 ≤ locDens θ Ω G x := by
  let gHat : E d → ℂ := 𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ))
  let h : E d → ℂ := Ω.indicator (fun y => (starRingEnd ℂ) (gHat (x - y)))
  have hgHat_cont : Continuous gHat :=
    continuous_fourierInv_of_integrable (gMinus_ofReal_integrable (d := d) θ)
  have hgHat_sub_cont : Continuous (fun y : E d => gHat (x - y)) :=
    hgHat_cont.comp (continuous_const.sub continuous_id)
  have hnorm_sq : ∀ y, ‖h y‖ ^ 2 = Ω.indicator (fun y => ‖gHat (x - y)‖ ^ 2) y := by
    intro y
    by_cases hy : y ∈ Ω <;> simp [h, hy]
  have hh_meas : AEStronglyMeasurable h :=
    (continuous_star.comp_aestronglyMeasurable hgHat_sub_cont.aestronglyMeasurable).indicator hΩ
  let C : ℝ := ∫ ξ : E d, ‖(gMinus θ ξ : ℂ)‖
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hgHat_le : ∀ z, ‖gHat z‖ ≤ C := by
    intro z
    change ‖𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ)) z‖ ≤ _
    rw [fourierInv_apply_eq]
    simp_rw [circle_smul_eq_mul]
    calc ‖∫ ξ, ((Real.fourierChar (inner ℝ ξ z) : Circle) : ℂ) * (gMinus θ ξ : ℂ)‖
        ≤ ∫ ξ, ‖((Real.fourierChar (inner ℝ ξ z) : Circle) : ℂ) * (gMinus θ ξ : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ ξ, ‖(gMinus θ ξ : ℂ)‖ := by
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [norm_mul, norm_circle_coe, one_mul]
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hvol⟩
  have hind_const : Integrable (Ω.indicator (fun _ : E d => C ^ 2)) :=
    (integrable_indicator_iff hΩ).2 (integrable_const (C ^ 2))
  have hh_sq_int : Integrable (fun y => ‖h y‖ ^ 2) := by
    refine hind_const.mono' ((continuous_pow 2).comp_aestronglyMeasurable hh_meas.norm)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hnorm_sq y]
    by_cases hy : y ∈ Ω
    · simp only [indicator_of_mem hy]
      have h1 := hgHat_le (x - y)
      have h2 := norm_nonneg (gHat (x - y))
      nlinarith
    · simp [hy]
  have hh_l2 : MemLp h 2 := (memLp_two_iff_integrable_sq_norm hh_meas).2 hh_sq_int
  have hnorm_ip : ∀ l, ‖filt (gMinus θ) (G l) x‖ = ‖ip (G l) h‖ := by
    intro l
    have hu := hG.mem l
    have hu_cont : Continuous (G l) := hu.1.continuous
    have hu_int : Integrable (G l) := hu_cont.integrable_of_hasCompactSupport hu.2.1
    have hfilt : filt (gMinus θ) (G l) x = ∫ y, G l y * gHat (x - y) :=
      filt_eq_conv (continuous_gMinus θ) (integrable_gMinus θ) hu_cont hu_int x
    have hip : ip (G l) h = (starRingEnd ℂ) (filt (gMinus θ) (G l) x) := by
      rw [hfilt, ← integral_conj]
      unfold ip
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Ω
      · simp [h, hy]
      · have hzero : G l y = 0 := by
          by_contra hne
          exact hy (hu.2.2 (subset_tsupport (G l) hne))
        simp [h, hy, hzero]
    rw [hip]
    simp
  have hbessel : ∑ l, ‖filt (gMinus θ) (G l) x‖ ^ 2 ≤ ∫ y in Ω, ‖gHat (x - y)‖ ^ 2 := by
    have h1 := hG.bessel h hh_l2
    have h2 : (∫ y, ‖h y‖ ^ 2) = ∫ y in Ω, ‖gHat (x - y)‖ ^ 2 := by
      rw [← integral_indicator hΩ]
      refine integral_congr_ae (Eventually.of_forall fun y => hnorm_sq y)
    have h3 : (∑ l, ‖filt (gMinus θ) (G l) x‖ ^ 2) = ∑ l, ‖ip (G l) h‖ ^ 2 :=
      Finset.sum_congr rfl fun l _ => by rw [hnorm_ip l]
    linarith
  have hplus_nonneg : 0 ≤ ∑ l, ‖filt (gPlus θ) (G l) x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold locDens
  change 0 ≤ (∑ l, ‖filt (gPlus θ) (G l) x‖ ^ 2) +
    ((∫ y in Ω, ‖gHat (x - y)‖ ^ 2) - ∑ l, ‖filt (gMinus θ) (G l) x‖ ^ 2)
  linarith

theorem integral_locDens (hd : 1 ≤ d) {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {ι : Type}
    [Fintype ι] {G : ι → E d → ℂ} (hG : IsBessel Ω G) (θ : ℝ) :
    Integrable (locDens θ Ω G) ∧
    ∫ x, locDens θ Ω G x = seaEnergy d θ * volume.real Ω - ∑ l, (θ * mass (G l) - energy (G l)) := by
  have _ := hΩ
  have hplus : ∀ l,
      Integrable (fun x => ‖filt (gPlus θ) (G l) x‖ ^ 2) ∧
      Integrable (fun ξ => gPlus θ ξ ^ 2 * ‖𝓕 (G l) ξ‖ ^ 2) ∧
      ∫ x, ‖filt (gPlus θ) (G l) x‖ ^ 2 = ∫ ξ, gPlus θ ξ ^ 2 * ‖𝓕 (G l) ξ‖ ^ 2 :=
    fun l => filt_gPlus_spec hd (testFunctions_mono (subset_univ _) (hG.mem l)) θ
  have hminus : ∀ l,
      Integrable (fun x => ‖filt (gMinus θ) (G l) x‖ ^ 2) ∧
      Integrable (fun ξ => gMinus θ ξ ^ 2 * ‖𝓕 (G l) ξ‖ ^ 2) ∧
      ∫ x, ‖filt (gMinus θ) (G l) x‖ ^ 2 = ∫ ξ, gMinus θ ξ ^ 2 * ‖𝓕 (G l) ξ‖ ^ 2 :=
    fun l => filt_gMinus_spec (testFunctions_mono (subset_univ _) (hG.mem l)) θ
  have hsea := seaTerm_spec (d := d) hvol θ
  have hT1 : Integrable (fun x => ∑ l, ‖filt (gPlus θ) (G l) x‖ ^ 2) :=
    integrable_finset_sum Finset.univ fun l _ => (hplus l).1
  have hT2 : Integrable (fun x => ∫ y in Ω, ‖𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ)) (x - y)‖ ^ 2) :=
    hsea.1
  have hT3 : Integrable (fun x => ∑ l, ‖filt (gMinus θ) (G l) x‖ ^ 2) :=
    integrable_finset_sum Finset.univ fun l _ => (hminus l).1
  have hT23 : Integrable (fun x =>
      (∫ y in Ω, ‖𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ)) (x - y)‖ ^ 2) -
        ∑ l, ‖filt (gMinus θ) (G l) x‖ ^ 2) :=
    hT2.sub hT3
  refine ⟨hT1.add hT23, ?_⟩
  change ∫ x, (∑ l, ‖filt (gPlus θ) (G l) x‖ ^ 2) +
    ((∫ y in Ω, ‖𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ)) (x - y)‖ ^ 2) -
      ∑ l, ‖filt (gMinus θ) (G l) x‖ ^ 2) = _
  rw [integral_add hT1 hT23, integral_sub hT2 hT3, hsea.2]
  rw [integral_finset_sum Finset.univ fun l _ => (hplus l).1,
    integral_finset_sum Finset.univ fun l _ => (hminus l).1]
  have hdiff :
      (∑ l, ∫ x, ‖filt (gPlus θ) (G l) x‖ ^ 2) - (∑ l, ∫ x, ‖filt (gMinus θ) (G l) x‖ ^ 2) =
      -(∑ l, (θ * mass (G l) - energy (G l))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hu : G l ∈ testFunctions univ := testFunctions_mono (subset_univ _) (hG.mem l)
    rw [(hplus l).2.2, (hminus l).2.2, ← integral_sub (hplus l).2.1 (hminus l).2.1]
    have hpt : (fun ξ => gPlus θ ξ ^ 2 * ‖𝓕 (G l) ξ‖ ^ 2 - gMinus θ ξ ^ 2 * ‖𝓕 (G l) ξ‖ ^ 2) =
        fun ξ => kin ξ * ‖𝓕 (G l) ξ‖ ^ 2 - θ * ‖𝓕 (G l) ξ‖ ^ 2 := by
      ext ξ
      rw [← sub_mul, gPlus_sq_sub_gMinus_sq, sub_mul]
    rw [hpt, integral_sub (energy_eq hu).1 ((mass_eq hu).1.const_mul θ), integral_const_mul,
      ← (energy_eq hu).2, ← (mass_eq hu).2]
    ring
  linarith

end OptimalBalls

end
