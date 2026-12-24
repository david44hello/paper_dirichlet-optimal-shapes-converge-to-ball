-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.LocalDensity
public import OptimalBalls.CubeCut

/-! # The mass of a state in a set, and measurability in the energy -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- `𝒳_θ(Γ,Ω)` for a finite family. -/
def famExcess (θ : ℝ) (Ω : Set (E d)) {ι : Type} [Fintype ι] (G : ι → E d → ℂ) : ℝ :=
  seaEnergy d θ * volume.real Ω - ∑ l, (θ * mass (G l) - energy (G l))

theorem famExcess_nonneg (hd : 1 ≤ d) {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {ι : Type}
    [Fintype ι] {G : ι → E d → ℂ} (hG : IsBessel Ω G) (θ : ℝ) : 0 ≤ famExcess θ Ω G := by
  exact sub_nonneg.mpr (hG.trace_le hΩ hvol θ)

private lemma test_univ {Ω : Set (E d)} {u : E d → ℂ} (hu : u ∈ testFunctions Ω) :
    u ∈ testFunctions (univ : Set (E d)) :=
  ⟨hu.1, hu.2.1, subset_univ _⟩

private lemma circle_smul_eq_mul (z : Circle) (w : ℂ) : z • w = (z : ℂ) * w := rfl

private lemma circle_smul_norm (z : Circle) (w : ℂ) : ‖z • w‖ = ‖w‖ := by
  change ‖(z : ℂ) * w‖ = ‖w‖
  rw [norm_mul, mem_sphere_zero_iff_norm.mp z.2, one_mul]

private lemma conj_fourierChar (t : ℝ) :
    (starRingEnd ℂ) (Real.fourierChar t : ℂ) = (Real.fourierChar (-t) : ℂ) := by
  have hnorm : ‖(Real.fourierChar t : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp (Real.fourierChar t).2
  have h1 : (Real.fourierChar t : ℂ) * (starRingEnd ℂ) (Real.fourierChar t : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have h2 : (Real.fourierChar (-t) : ℂ) * (Real.fourierChar t : ℂ) = 1 := by
    have hmul : Real.fourierChar (-t) * Real.fourierChar t = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    simpa using congrArg (fun z : Circle => (z : ℂ)) hmul
  calc (starRingEnd ℂ) (Real.fourierChar t : ℂ)
      = ((Real.fourierChar (-t) : ℂ) * (Real.fourierChar t : ℂ)) *
          (starRingEnd ℂ) (Real.fourierChar t : ℂ) := by rw [h2, one_mul]
    _ = (Real.fourierChar (-t) : ℂ) *
          ((Real.fourierChar t : ℂ) * (starRingEnd ℂ) (Real.fourierChar t : ℂ)) := by ring
    _ = (Real.fourierChar (-t) : ℂ) := by rw [h1, mul_one]

private lemma fourier_eq_int (u : E d → ℂ) (w : E d) :
    𝓕 u w = ∫ v : E d, Real.fourierChar (-inner ℝ v w) • u v := by
  simp [FourierTransform.fourier, VectorFourier.fourierIntegral, innerₗ_apply_apply]

private lemma fourierInv_eq_int (f : E d → ℂ) (w : E d) :
    𝓕⁻ f w = ∫ v : E d, Real.fourierChar (inner ℝ v w) • f v := by
  simp [FourierTransformInv.fourierInv, VectorFourier.fourierIntegral, innerₗ_apply_apply]

private lemma continuous_kin : Continuous (kin : E d → ℝ) :=
  (continuous_const.mul continuous_norm).pow 2

private lemma continuous_gPlus : Continuous fun p : ℝ × E d => gPlus p.1 p.2 :=
  Real.continuous_sqrt.comp (((continuous_kin.comp continuous_snd).sub continuous_fst).max continuous_const)

private lemma continuous_gMinus : Continuous fun p : ℝ × E d => gMinus p.1 p.2 :=
  Real.continuous_sqrt.comp ((continuous_fst.sub (continuous_kin.comp continuous_snd)).max continuous_const)

private lemma fourier_zero : 𝓕 (0 : E d → ℂ) = 0 := by
  ext w
  rw [fourier_eq_int]
  simp

private lemma filt_zero (g : E d → ℝ) (x : E d) : filt g 0 x = 0 := by
  unfold filt
  rw [fourierInv_eq_int]
  simp [fourier_zero]

private lemma measurable_fourier_of_measurable {u : E d → ℂ} (hu : Measurable u) :
    Measurable (𝓕 u) := by
  have h : (𝓕 u) = fun w : E d => ∫ v : E d, (Real.fourierChar (-inner ℝ v w) : ℂ) * u v := by
    ext w
    rw [fourier_eq_int]
    rfl
  rw [h]
  have h1 : Measurable fun p : E d × E d => (Real.fourierChar (-inner ℝ p.2 p.1) : ℂ) :=
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((continuous_inner.comp (continuous_snd.prodMk continuous_fst)).neg))).measurable
  exact (h1.mul (hu.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_fourierInv_of_measurable {f : E d → ℂ} (hf : Measurable f) :
    Measurable (𝓕⁻ f) := by
  have h : (𝓕⁻ f) = fun w : E d => ∫ v : E d, (Real.fourierChar (inner ℝ v w) : ℂ) * f v := by
    ext w
    rw [fourierInv_eq_int]
    rfl
  rw [h]
  have h1 : Measurable fun p : E d × E d => (Real.fourierChar (inner ℝ p.2 p.1) : ℂ) :=
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_inner.comp (continuous_snd.prodMk continuous_fst)))).measurable
  exact (h1.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_fourierInv_param {α : Type*} [MeasurableSpace α]
    (F : α → E d → ℂ) (hF : Measurable fun p : α × E d => F p.1 p.2) :
    Measurable fun q : α × E d => 𝓕⁻ (F q.1) q.2 := by
  have h : (fun q : α × E d => 𝓕⁻ (F q.1) q.2) =
      fun q : α × E d => ∫ ξ : E d, (Real.fourierChar (inner ℝ ξ q.2) : ℂ) * F q.1 ξ := by
    ext q
    rw [fourierInv_eq_int]
    rfl
  rw [h]
  have hinner0 : Measurable fun z : E d × E d => inner ℝ z.1 z.2 := continuous_inner.measurable
  have hpair : Measurable fun p : (α × E d) × E d => (p.2, p.1.2) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hinner : Measurable fun p : (α × E d) × E d => inner ℝ p.2 p.1.2 :=
    Measurable.comp (g := fun z : E d × E d => inner ℝ z.1 z.2)
      (f := fun p : (α × E d) × E d => (p.2, p.1.2)) hinner0 hpair
  have hchar : Measurable fun t : ℝ => (Real.fourierChar t : ℂ) :=
    (continuous_subtype_val.comp Real.continuous_fourierChar).measurable
  have h1 : Measurable fun p : (α × E d) × E d => (Real.fourierChar (inner ℝ p.2 p.1.2) : ℂ) :=
    Measurable.comp (g := fun t : ℝ => (Real.fourierChar t : ℂ))
      (f := fun p : (α × E d) × E d => inner ℝ p.2 p.1.2) hchar hinner
  have h2 : Measurable fun p : (α × E d) × E d => F p.1.1 p.2 :=
    Measurable.comp (g := fun p : α × E d => F p.1 p.2)
      (f := fun p : (α × E d) × E d => (p.1.1, p.2)) hF
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (h1.mul h2).stronglyMeasurable.integral_prod_right.measurable

private def lowFreq (d : ℕ) : Set (E d) := {ξ : E d | kin ξ ≤ 4}

private lemma lowFreq_eq_closedBall :
    lowFreq d = Metric.closedBall (0 : E d) (1 / Real.pi) := by
  ext ξ
  simp only [lowFreq, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, kin]
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · intro h
    have h1 : 2 * Real.pi * ‖ξ‖ ≤ 2 := by nlinarith [norm_nonneg ξ]
    rw [le_div_iff₀ hpi]
    nlinarith
  · intro h
    rw [le_div_iff₀ hpi] at h
    have h1 : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
    have h2 : 2 * Real.pi * ‖ξ‖ = 2 * (‖ξ‖ * Real.pi) := by ring
    nlinarith

private lemma measurableSet_lowFreq : MeasurableSet (lowFreq d) := by
  rw [lowFreq_eq_closedBall]
  exact measurableSet_closedBall

private lemma volume_lowFreq_lt_top : volume (lowFreq d) < ⊤ := by
  rw [lowFreq_eq_closedBall]
  exact measure_closedBall_lt_top

private lemma test_integrable {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) :
    Integrable u :=
  hu.1.continuous.integrable_of_hasCompactSupport hu.2.1

private lemma test_memLp_two {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) :
    MemLp u 2 := by
  rw [memLp_two_iff_integrable_sq_norm hu.1.continuous.aestronglyMeasurable]
  have hcs : HasCompactSupport fun x : E d => ‖u x‖ ^ 2 := by
    refine HasCompactSupport.of_support_subset_isCompact hu.2.1 fun x hx => ?_
    exact subset_tsupport u fun h0 => hx (by simp [h0])
  exact (hu.1.continuous.norm.pow 2).integrable_of_hasCompactSupport hcs

private lemma test_integrable_fourier {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) :
    Integrable (𝓕 u) := by
  obtain ⟨C, hC⟩ := fourier_decay hu (d + 1)
  have hr : (Module.finrank ℝ (E d) : ℝ) < ((d + 1 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    push_cast
    linarith
  have hint : Integrable (fun ξ : E d => (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
    integrable_one_add_norm hr
  refine (hint.const_mul C).mono'
    (measurable_fourier_of_measurable hu.1.continuous.measurable).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall hC

private lemma test_fourier_inversion {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) (x : E d) :
    𝓕⁻ (𝓕 u) x = u x :=
  (test_integrable hu).fourierInv_fourier_eq (test_integrable_fourier hu) hu.1.continuous.continuousAt

private def lowProj (u : E d → ℂ) : E d → ℂ :=
  𝓕⁻ ((lowFreq d).indicator (𝓕 u))

private def highProj (u : E d → ℂ) : E d → ℂ :=
  𝓕⁻ ((lowFreq d)ᶜ.indicator (𝓕 u))

private lemma lowProj_add_highProj {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) (x : E d) :
    lowProj u x + highProj u x = u x := by
  have hf : Integrable (𝓕 u) := test_integrable_fourier hu
  have hc : Continuous fun ξ : E d => (Real.fourierChar (inner ℝ ξ x) : ℂ) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  have h1 : Integrable (fun ξ : E d => Real.fourierChar (inner ℝ ξ x) • (lowFreq d).indicator (𝓕 u) ξ) := by
    refine (hf.indicator measurableSet_lowFreq).norm.mono' ?_ ?_
    · exact (hc.measurable.mul
        ((measurable_fourier_of_measurable hu.1.continuous.measurable).indicator
          measurableSet_lowFreq)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => le_of_eq (circle_smul_norm _ _)
  have h2 : Integrable (fun ξ : E d => Real.fourierChar (inner ℝ ξ x) • (lowFreq d)ᶜ.indicator (𝓕 u) ξ) := by
    refine (hf.indicator measurableSet_lowFreq.compl).norm.mono' ?_ ?_
    · exact (hc.measurable.mul
        ((measurable_fourier_of_measurable hu.1.continuous.measurable).indicator
          measurableSet_lowFreq.compl)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => le_of_eq (circle_smul_norm _ _)
  calc lowProj u x + highProj u x
      = (∫ ξ, Real.fourierChar (inner ℝ ξ x) • (lowFreq d).indicator (𝓕 u) ξ) +
          (∫ ξ, Real.fourierChar (inner ℝ ξ x) • (lowFreq d)ᶜ.indicator (𝓕 u) ξ) := by
        simp only [lowProj, highProj, fourierInv_eq_int]
    _ = ∫ ξ, (Real.fourierChar (inner ℝ ξ x) • (lowFreq d).indicator (𝓕 u) ξ +
          Real.fourierChar (inner ℝ ξ x) • (lowFreq d)ᶜ.indicator (𝓕 u) ξ) := (integral_add h1 h2).symm
    _ = ∫ ξ, Real.fourierChar (inner ℝ ξ x) • 𝓕 u ξ := by
        congr 1; ext ξ
        by_cases hξ : ξ ∈ lowFreq d <;> simp [hξ]
    _ = 𝓕⁻ (𝓕 u) x := (fourierInv_eq_int (𝓕 u) x).symm
    _ = u x := test_fourier_inversion hu x

private lemma lowProj_sum_le {Ω : Set (E d)} {ι : Type} [Fintype ι] {G : ι → E d → ℂ}
    (hG : IsBessel Ω G) (x : E d) :
    ∑ l, ‖lowProj (G l) x‖ ^ 2 ≤ volume.real (lowFreq d) := by
  let g : E d → ℂ := (lowFreq d).indicator (fun ξ => (Real.fourierChar (-inner ℝ ξ x) : ℂ))
  haveI : IsFiniteMeasure (volume.restrict (lowFreq d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_lowFreq_lt_top⟩
  have h1_int : Integrable ((lowFreq d).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_lowFreq).mpr (integrable_const (1 : ℝ))
  have hg_meas : Measurable g :=
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const).neg)).measurable.indicator measurableSet_lowFreq
  have hg_norm : ∀ ξ, ‖g ξ‖ = (lowFreq d).indicator (fun _ => (1 : ℝ)) ξ := fun ξ => by
    by_cases hξ : ξ ∈ lowFreq d
    · simp [g, hξ, mem_sphere_zero_iff_norm.mp (Real.fourierChar (-inner ℝ ξ x)).2]
    · simp [g, hξ]
  have hg1 : Integrable g :=
    h1_int.mono' hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => le_of_eq (hg_norm ξ))
  have hg_sq_eq : (fun ξ => ‖g ξ‖ ^ 2) = (lowFreq d).indicator (fun _ => (1 : ℝ)) := by
    ext ξ; rw [hg_norm]; by_cases hξ : ξ ∈ lowFreq d <;> simp [hξ]
  have hg2 : MemLp g 2 := by
    rw [memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable, hg_sq_eq]
    exact h1_int
  have hg_int_sq : ∫ ξ, ‖g ξ‖ ^ 2 = volume.real (lowFreq d) := by
    rw [hg_sq_eq, integral_indicator_const _ measurableSet_lowFreq, smul_eq_mul, mul_one]
  obtain ⟨hh2, hh_norm⟩ := plancherel_inv hg1 hg2
  have hnorm_eq : ∀ l, ‖lowProj (G l) x‖ = ‖ip (G l) (𝓕⁻ g)‖ := by
    intro l
    have hu : G l ∈ testFunctions (univ : Set (E d)) := test_univ (hG.mem l)
    have hf1 : Integrable (𝓕 (G l)) := test_integrable_fourier hu
    have hf2 : MemLp (𝓕 (G l)) 2 := (plancherel (test_integrable hu) (test_memLp_two hu)).1
    have hinv : 𝓕⁻ (𝓕 (G l)) = G l := funext (test_fourier_inversion hu)
    have hpars : ip (G l) (𝓕⁻ g) = ip (𝓕 (G l)) g := by
      simpa [hinv] using parseval_inv hf1 hf2 hg1 hg2
    have hconj : (starRingEnd ℂ) (lowProj (G l) x) = ip (𝓕 (G l)) g := by
      unfold lowProj ip
      rw [fourierInv_eq_int, ← integral_conj]
      congr 1; ext ξ
      by_cases hξ : ξ ∈ lowFreq d
      · simp only [g, Set.indicator_of_mem hξ, circle_smul_eq_mul, map_mul, conj_fourierChar]
        ring
      · simp [g, hξ]
    rw [← RCLike.norm_conj (K := ℂ) (lowProj (G l) x), hconj, ← hpars]
  calc ∑ l, ‖lowProj (G l) x‖ ^ 2
      = ∑ l, ‖ip (G l) (𝓕⁻ g)‖ ^ 2 := Finset.sum_congr rfl fun l _ => by rw [hnorm_eq l]
    _ ≤ ∫ y, ‖𝓕⁻ g y‖ ^ 2 := hG.bessel (𝓕⁻ g) hh2
    _ = ∫ ξ, ‖g ξ‖ ^ 2 := hh_norm
    _ = volume.real (lowFreq d) := hg_int_sq

private lemma integrable_seaIntegrand (θ : ℝ) (hθ : θ ≤ 1) :
    Integrable (fun ξ : E d => max (θ - kin ξ) 0) := by
  have hcont : Continuous fun ξ : E d => max (θ - kin ξ) 0 :=
    (continuous_const.sub continuous_kin).max continuous_const
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E d) (1 / Real.pi)) ?_
  rw [← lowFreq_eq_closedBall]
  intro ξ hξ
  by_contra hnot
  have h4 : 4 < kin ξ := not_le.mp hnot
  have h0 : max (θ - kin ξ) 0 = 0 := max_eq_right (by linarith)
  exact hξ h0

private lemma famExcess_lower_high {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) {Ω : Set (E d)}
    (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {ι : Type} [Fintype ι]
    {G : ι → E d → ℂ} (hG : IsBessel Ω G) :
    Integrable (fun ξ : E d => max (kin ξ - θ) 0 * ∑ l, ‖𝓕 (G l) ξ‖ ^ 2) ∧
    ∫ ξ : E d, max (kin ξ - θ) 0 * ∑ l, ‖𝓕 (G l) ξ‖ ^ 2 ≤ famExcess θ Ω G := by
  let M : E d → ℝ := fun ξ => ∑ l, ‖𝓕 (G l) ξ‖ ^ 2
  have hM_int : Integrable M :=
    integrable_finset_sum _ fun l _ => (mass_eq (test_univ (hG.mem l))).1
  have hkinM_eq : (fun ξ => kin ξ * M ξ) = fun ξ => ∑ l, kin ξ * ‖𝓕 (G l) ξ‖ ^ 2 := by
    ext ξ; exact Finset.mul_sum _ _ _
  have hkinM_int : Integrable (fun ξ => kin ξ * M ξ) := by
    rw [hkinM_eq]
    exact integrable_finset_sum _ fun l _ => (energy_eq (test_univ (hG.mem l))).1
  have hsea_int : Integrable (fun ξ : E d => max (θ - kin ξ) 0) :=
    integrable_seaIntegrand θ hθ.2
  have hpos_int : Integrable (fun ξ : E d => max (kin ξ - θ) 0 * M ξ) := by
    refine hkinM_int.mono' ?_ ?_
    · exact ((continuous_kin.sub continuous_const).max continuous_const).aestronglyMeasurable.mul
        hM_int.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ξ => ?_
      have hMnn : 0 ≤ M ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hknn : 0 ≤ kin ξ := sq_nonneg _
      have hle : max (kin ξ - θ) 0 ≤ kin ξ := max_le (by linarith [hθ.1]) hknn
      rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) hMnn)]
      exact mul_le_mul_of_nonneg_right hle hMnn
  have hsplit : ∀ ξ : E d,
      max (θ - kin ξ) 0 * volume.real Ω - (θ * M ξ - kin ξ * M ξ) =
        max (θ - kin ξ) 0 * (volume.real Ω - M ξ) + max (kin ξ - θ) 0 * M ξ := by
    intro ξ
    have hmax : max (θ - kin ξ) 0 - max (kin ξ - θ) 0 = θ - kin ξ := by
      rcases le_total (kin ξ) θ with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    calc max (θ - kin ξ) 0 * volume.real Ω - (θ * M ξ - kin ξ * M ξ)
        = max (θ - kin ξ) 0 * volume.real Ω - (θ - kin ξ) * M ξ := by ring
      _ = max (θ - kin ξ) 0 * volume.real Ω - (max (θ - kin ξ) 0 - max (kin ξ - θ) 0) * M ξ := by
          rw [hmax]
      _ = max (θ - kin ξ) 0 * (volume.real Ω - M ξ) + max (kin ξ - θ) 0 * M ξ := by ring
  have hrem_int : Integrable (fun ξ : E d => max (θ - kin ξ) 0 * (volume.real Ω - M ξ)) := by
    have h_eq : (fun ξ : E d => max (θ - kin ξ) 0 * (volume.real Ω - M ξ)) =
        fun ξ => (max (θ - kin ξ) 0 * volume.real Ω - (θ * M ξ - kin ξ * M ξ)) -
          max (kin ξ - θ) 0 * M ξ := by
      ext ξ; linarith [hsplit ξ]
    rw [h_eq]
    exact ((hsea_int.mul_const _).sub ((hM_int.const_mul θ).sub hkinM_int)).sub hpos_int
  have hsum_eq : ∑ l, (θ * mass (G l) - energy (G l)) = ∫ ξ : E d, (θ * M ξ - kin ξ * M ξ) := by
    calc ∑ l, (θ * mass (G l) - energy (G l))
        = ∑ l, (θ * (∫ ξ, ‖𝓕 (G l) ξ‖ ^ 2) - ∫ ξ, kin ξ * ‖𝓕 (G l) ξ‖ ^ 2) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [(mass_eq (test_univ (hG.mem l))).2, (energy_eq (test_univ (hG.mem l))).2]
      _ = ∑ l, ∫ ξ, (θ * ‖𝓕 (G l) ξ‖ ^ 2 - kin ξ * ‖𝓕 (G l) ξ‖ ^ 2) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← integral_const_mul, ← integral_sub
            ((mass_eq (test_univ (hG.mem l))).1.const_mul θ)
            (energy_eq (test_univ (hG.mem l))).1]
      _ = ∫ ξ, ∑ l, (θ * ‖𝓕 (G l) ξ‖ ^ 2 - kin ξ * ‖𝓕 (G l) ξ‖ ^ 2) :=
          (integral_finset_sum _ fun l _ =>
            ((mass_eq (test_univ (hG.mem l))).1.const_mul θ).sub
              (energy_eq (test_univ (hG.mem l))).1).symm
      _ = ∫ ξ, (θ * M ξ - kin ξ * M ξ) := by
          congr 1; ext ξ
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine ⟨hpos_int, ?_⟩
  have hdiff_int : Integrable (fun ξ : E d => θ * M ξ - kin ξ * M ξ) :=
    (hM_int.const_mul θ).sub hkinM_int
  have hfam_eq : famExcess θ Ω G =
      (∫ ξ : E d, max (θ - kin ξ) 0 * (volume.real Ω - M ξ)) +
        ∫ ξ : E d, max (kin ξ - θ) 0 * M ξ := by
    unfold famExcess seaEnergy
    rw [← integral_mul_const, hsum_eq, ← integral_sub (hsea_int.mul_const (volume.real Ω)) hdiff_int]
    have hfun : (fun ξ : E d => max (θ - kin ξ) 0 * volume.real Ω - (θ * M ξ - kin ξ * M ξ)) =
        fun ξ => max (θ - kin ξ) 0 * (volume.real Ω - M ξ) + max (kin ξ - θ) 0 * M ξ :=
      funext hsplit
    rw [hfun, integral_add hrem_int hpos_int]
  have hrem_nn : 0 ≤ ∫ ξ : E d, max (θ - kin ξ) 0 * (volume.real Ω - M ξ) :=
    integral_nonneg fun ξ =>
      mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (hG.momentum_le hΩ hvol ξ))
  linarith

/-- The mass of the state in a set `A` is at most a constant times `|A|` plus the excess. This replaces the pointwise
bound of the density by the heat kernel in the paper. -/
theorem dens_mass_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ Ω : Set (E d), MeasurableSet Ω →
    volume Ω ≠ ⊤ → ∀ (ι : Type) [Fintype ι] (G : ι → E d → ℂ), IsBessel Ω G → ∀ A : Set (E d), MeasurableSet A →
    volume A ≠ ⊤ → ∫ x in A, dens G x ≤ C * (volume.real A + famExcess θ Ω G) := by
  let D : ℝ := volume.real (lowFreq d)
  let C : ℝ := max (2 * D) (2 / 3)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro θ hθ Ω hΩ hvol ι _ G hG A hA hAvol
  haveI : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hAvol⟩
  have hdens_int : IntegrableOn (dens G) A := by
    refine integrable_finset_sum _ fun l _ => ?_
    exact ((memLp_two_iff_integrable_sq_norm (hG.mem l).1.continuous.aestronglyMeasurable).mp
      (test_memLp_two (test_univ (hG.mem l)))).integrableOn
  have hP_meas : Measurable fun x : E d => ∑ l, ‖lowProj (G l) x‖ ^ 2 := by
    refine Finset.measurable_sum _ fun l _ => ?_
    have hfl : Measurable ((lowFreq d).indicator (𝓕 (G l))) :=
      (measurable_fourier_of_measurable (hG.mem l).1.continuous.measurable).indicator measurableSet_lowFreq
    exact (measurable_fourierInv_of_measurable hfl).norm.pow_const 2
  have hP_pt : ∀ x : E d, ∑ l, ‖lowProj (G l) x‖ ^ 2 ≤ D := fun x => lowProj_sum_le hG x
  have hP_int : IntegrableOn (fun x : E d => ∑ l, ‖lowProj (G l) x‖ ^ 2) A := by
    refine (integrable_const D).mono' hP_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hP_pt x
  have hP_bound : ∫ x in A, ∑ l, ‖lowProj (G l) x‖ ^ 2 ≤ D * volume.real A := by
    calc ∫ x in A, ∑ l, ‖lowProj (G l) x‖ ^ 2
        ≤ ∫ _x in A, D := integral_mono hP_int (integrable_const D) hP_pt
      _ = volume.real A * D := by rw [setIntegral_const, smul_eq_mul]
      _ = D * volume.real A := mul_comm _ _
  have hQ_sq : ∀ l, Integrable (fun x : E d => ‖highProj (G l) x‖ ^ 2) ∧
      Integrable (fun ξ : E d => ‖(lowFreq d)ᶜ.indicator (𝓕 (G l)) ξ‖ ^ 2) ∧
      ∫ x : E d, ‖highProj (G l) x‖ ^ 2 = ∫ ξ : E d, ‖(lowFreq d)ᶜ.indicator (𝓕 (G l)) ξ‖ ^ 2 := by
    intro l
    have hu : G l ∈ testFunctions (univ : Set (E d)) := test_univ (hG.mem l)
    have hq1 : Integrable ((lowFreq d)ᶜ.indicator (𝓕 (G l))) :=
      (test_integrable_fourier hu).indicator measurableSet_lowFreq.compl
    have hq2 : MemLp ((lowFreq d)ᶜ.indicator (𝓕 (G l))) 2 :=
      (plancherel (test_integrable hu) (test_memLp_two hu)).1.indicator
        (measurableSet_lowFreq (d := d)).compl.nullMeasurableSet
    obtain ⟨hQ2, hQeq⟩ := plancherel_inv hq1 hq2
    exact ⟨(memLp_two_iff_integrable_sq_norm hQ2.aestronglyMeasurable).mp hQ2,
      (memLp_two_iff_integrable_sq_norm hq2.aestronglyMeasurable).mp hq2, hQeq⟩
  have hQ_int : IntegrableOn (fun x : E d => ∑ l, ‖highProj (G l) x‖ ^ 2) A :=
    integrable_finset_sum _ fun l _ => (hQ_sq l).1.integrableOn
  obtain ⟨hpos_int, hfam_lower⟩ := famExcess_lower_high hθ hΩ hvol hG
  have hQ_bound : ∫ x in A, ∑ l, ‖highProj (G l) x‖ ^ 2 ≤ (1 / 3 : ℝ) * famExcess θ Ω G := by
    calc ∫ x in A, ∑ l, ‖highProj (G l) x‖ ^ 2
        = ∑ l, ∫ x in A, ‖highProj (G l) x‖ ^ 2 :=
          integral_finset_sum _ fun l _ => (hQ_sq l).1.integrableOn
      _ ≤ ∑ l, ∫ ξ : E d, ‖(lowFreq d)ᶜ.indicator (𝓕 (G l)) ξ‖ ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [← (hQ_sq l).2.2]
          exact setIntegral_le_integral (hQ_sq l).1 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      _ = ∫ ξ : E d, ∑ l, ‖(lowFreq d)ᶜ.indicator (𝓕 (G l)) ξ‖ ^ 2 :=
          (integral_finset_sum _ fun l _ => (hQ_sq l).2.1).symm
      _ ≤ ∫ ξ : E d, (1 / 3 : ℝ) * (max (kin ξ - θ) 0 * ∑ l, ‖𝓕 (G l) ξ‖ ^ 2) := by
          refine integral_mono (integrable_finset_sum _ fun l _ => (hQ_sq l).2.1)
            (hpos_int.const_mul (1 / 3)) fun ξ => ?_
          have hMnn : 0 ≤ ∑ l, ‖𝓕 (G l) ξ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          by_cases hξ : ξ ∈ lowFreq d
          · have h0 : ∑ l, ‖(lowFreq d)ᶜ.indicator (𝓕 (G l)) ξ‖ ^ 2 = 0 := by simp [hξ]
            rw [h0]
            positivity
          · have h1 : ∑ l, ‖(lowFreq d)ᶜ.indicator (𝓕 (G l)) ξ‖ ^ 2 = ∑ l, ‖𝓕 (G l) ξ‖ ^ 2 := by
              simp [hξ]
            rw [h1]
            have hkin4 : 4 < kin ξ := not_le.mp hξ
            have h3 : 3 ≤ max (kin ξ - θ) 0 := le_trans (by linarith [hθ.2]) (le_max_left _ _)
            nlinarith
      _ = (1 / 3 : ℝ) * ∫ ξ : E d, max (kin ξ - θ) 0 * ∑ l, ‖𝓕 (G l) ξ‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ (1 / 3 : ℝ) * famExcess θ Ω G := by linarith [hfam_lower]
  have hpt : ∀ x : E d, dens G x ≤
      2 * (∑ l, ‖lowProj (G l) x‖ ^ 2) + 2 * (∑ l, ‖highProj (G l) x‖ ^ 2) := by
    intro x
    unfold dens
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have hadd := lowProj_add_highProj (test_univ (hG.mem l)) x
    have htri : ‖G l x‖ ≤ ‖lowProj (G l) x‖ + ‖highProj (G l) x‖ := by
      rw [← hadd]; exact norm_add_le _ _
    nlinarith [norm_nonneg (G l x), norm_nonneg (lowProj (G l) x), norm_nonneg (highProj (G l) x),
      sq_nonneg (‖lowProj (G l) x‖ - ‖highProj (G l) x‖)]
  have hint_le : ∫ x in A, dens G x ≤
      2 * (∫ x in A, ∑ l, ‖lowProj (G l) x‖ ^ 2) + 2 * (∫ x in A, ∑ l, ‖highProj (G l) x‖ ^ 2) := by
    calc ∫ x in A, dens G x
        ≤ ∫ x in A, (2 * (∑ l, ‖lowProj (G l) x‖ ^ 2) + 2 * (∑ l, ‖highProj (G l) x‖ ^ 2)) :=
          integral_mono hdens_int ((hP_int.const_mul 2).add (hQ_int.const_mul 2)) hpt
      _ = (∫ x in A, 2 * ∑ l, ‖lowProj (G l) x‖ ^ 2) +
            (∫ x in A, 2 * ∑ l, ‖highProj (G l) x‖ ^ 2) :=
          integral_add (hP_int.const_mul 2) (hQ_int.const_mul 2)
      _ = 2 * (∫ x in A, ∑ l, ‖lowProj (G l) x‖ ^ 2) +
            2 * (∫ x in A, ∑ l, ‖highProj (G l) x‖ ^ 2) := by
          rw [integral_const_mul, integral_const_mul]
  have hC1 : (2 * D) * volume.real A ≤ C * volume.real A :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg
  have hC2 : (2 / 3 : ℝ) * famExcess θ Ω G ≤ C * famExcess θ Ω G :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (famExcess_nonneg hd hΩ hvol hG θ)
  have hdist : C * (volume.real A + famExcess θ Ω G) = C * volume.real A + C * famExcess θ Ω G := by
    ring
  linarith

theorem size_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set (E d), MeasurableSet Ω → volume Ω ≠ ⊤ →
    ∀ (ι : Type) [Fintype ι] (G : ι → E d → ℂ), IsBessel Ω G → (∀ l, energy (G l) ≤ mass (G l)) →
    size Ω G ≤ C * volume.real Ω := by
  have hsea : 0 ≤ seaEnergy d 2 := integral_nonneg fun _ => le_max_right _ _
  refine ⟨1 + 2 * seaEnergy d 2, by linarith, fun Ω hΩ hvol ι _ G hG hle => ?_⟩
  have hsum : ∑ l, (mass (G l) + energy (G l)) ≤ 2 * ∑ l, (2 * mass (G l) - energy (G l)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => by linarith [hle l]
  have htr := hG.trace_le hΩ hvol 2
  have hmul : (1 + 2 * seaEnergy d 2) * volume.real Ω =
      volume.real Ω + 2 * (seaEnergy d 2 * volume.real Ω) := by ring
  unfold size
  linarith

theorem measurable_locDens (hd : 1 ≤ d) {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {N : ℕ}
    {v : Fin N → E d → ℂ} (hv : IsBessel Ω v) {occ : Fin N → Set ℝ} (hocc : ∀ k, MeasurableSet (occ k)) :
    Measurable fun q : ℝ × E d => locDens q.1 Ω (occFam v occ q.1) q.2 := by
  have hplus : ∀ k : Fin N,
      Measurable fun q : ℝ × E d => ‖filt (gPlus q.1) (occFam v occ q.1 k) q.2‖ ^ 2 := by
    intro k
    have h_eq : (fun q : ℝ × E d => ‖filt (gPlus q.1) (occFam v occ q.1 k) q.2‖ ^ 2) =
        (Prod.fst ⁻¹' occ k).indicator (fun q : ℝ × E d => ‖filt (gPlus q.1) (v k) q.2‖ ^ 2) := by
      ext q
      by_cases hk : q.1 ∈ occ k <;> simp [occFam, hk, filt_zero]
    rw [h_eq]
    have hgP : Measurable fun p : ℝ × E d => (gPlus p.1 p.2 : ℂ) :=
      (Complex.continuous_ofReal.comp continuous_gPlus).measurable
    have hF : Measurable fun p : ℝ × E d => (gPlus p.1 p.2 : ℂ) * 𝓕 (v k) p.2 :=
      hgP.mul ((measurable_fourier_of_measurable (hv.mem k).1.continuous.measurable).comp measurable_snd)
    exact ((measurable_fourierInv_param (fun θ ξ => (gPlus θ ξ : ℂ) * 𝓕 (v k) ξ) hF).norm.pow_const 2).indicator
      ((hocc k).preimage measurable_fst)
  have hminus : ∀ k : Fin N,
      Measurable fun q : ℝ × E d => ‖filt (gMinus q.1) (occFam v occ q.1 k) q.2‖ ^ 2 := by
    intro k
    have h_eq : (fun q : ℝ × E d => ‖filt (gMinus q.1) (occFam v occ q.1 k) q.2‖ ^ 2) =
        (Prod.fst ⁻¹' occ k).indicator (fun q : ℝ × E d => ‖filt (gMinus q.1) (v k) q.2‖ ^ 2) := by
      ext q
      by_cases hk : q.1 ∈ occ k <;> simp [occFam, hk, filt_zero]
    rw [h_eq]
    have hgM : Measurable fun p : ℝ × E d => (gMinus p.1 p.2 : ℂ) :=
      (Complex.continuous_ofReal.comp continuous_gMinus).measurable
    have hF : Measurable fun p : ℝ × E d => (gMinus p.1 p.2 : ℂ) * 𝓕 (v k) p.2 :=
      hgM.mul ((measurable_fourier_of_measurable (hv.mem k).1.continuous.measurable).comp measurable_snd)
    exact ((measurable_fourierInv_param (fun θ ξ => (gMinus θ ξ : ℂ) * 𝓕 (v k) ξ) hF).norm.pow_const 2).indicator
      ((hocc k).preimage measurable_fst)
  have hsea : Measurable fun q : ℝ × E d =>
      ∫ y in Ω, ‖𝓕⁻ (fun ξ : E d => (gMinus q.1 ξ : ℂ)) (q.2 - y)‖ ^ 2 := by
    have hgM : Measurable fun p : ℝ × E d => (gMinus p.1 p.2 : ℂ) :=
      (Complex.continuous_ofReal.comp continuous_gMinus).measurable
    have hK : Measurable fun q : ℝ × E d => 𝓕⁻ (fun ξ : E d => (gMinus q.1 ξ : ℂ)) q.2 :=
      measurable_fourierInv_param (fun θ ξ => (gMinus θ ξ : ℂ)) hgM
    have hcomp : Measurable fun p : (ℝ × E d) × E d =>
        ‖𝓕⁻ (fun ξ : E d => (gMinus p.1.1 ξ : ℂ)) (p.1.2 - p.2)‖ ^ 2 :=
      (hK.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))).norm.pow_const 2
    exact hcomp.stronglyMeasurable.integral_prod_right.measurable
  unfold locDens
  exact (Finset.measurable_sum _ fun k _ => hplus k).add
    (hsea.sub (Finset.measurable_sum _ fun k _ => hminus k))

private lemma mass_zero : mass (0 : E d → ℂ) = 0 := by
  simp [mass]

private lemma energy_zero : energy (0 : E d → ℂ) = 0 := by
  change ∫ x : E d, ∑ i : Fin d, ‖fderiv ℝ (fun _ : E d => (0 : ℂ)) x (EuclideanSpace.single i 1)‖ ^ 2 = 0
  simp [fderiv_const]

private lemma famExcess_occFam {Ω : Set (E d)} {N : ℕ} (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ) (θ : ℝ) :
    famExcess θ Ω (occFam v occ θ) =
      seaEnergy d θ * volume.real Ω -
        ∑ k : Fin N, (occ k).indicator (fun t => t * mass (v k) - energy (v k)) θ := by
  unfold famExcess
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : θ ∈ occ k
  · simp [occFam, hk]
  · simp [occFam, hk, mass_zero, energy_zero]

private lemma integrable_famExcess_occFam {γ : ℝ} (hγ : 1 ≤ γ) {Ω : Set (E d)} {N : ℕ}
    (v : Fin N → E d → ℂ) {occ : Fin N → Set ℝ} (hocc : ∀ k, MeasurableSet (occ k)) :
    Integrable (fun θ => famExcess θ Ω (occFam v occ θ)) (rieszMeasure γ) := by
  haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure hγ
  have hae : ∀ᵐ θ ∂(rieszMeasure γ), θ ∈ Ioc (0 : ℝ) 1 := rieszMeasure_ae γ
  have h_eq : (fun θ => famExcess θ Ω (occFam v occ θ)) =
      fun θ => seaEnergy d θ * volume.real Ω -
        ∑ k : Fin N, (occ k).indicator (fun t => t * mass (v k) - energy (v k)) θ :=
    funext (famExcess_occFam v occ)
  rw [h_eq]
  have h1 : Integrable (fun θ => seaEnergy d θ * volume.real Ω) (rieszMeasure γ) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (continuous_seaEnergy (d := d)).continuousOn
    refine (integrable_const (C * ‖volume.real Ω‖)).mono' ?_ ?_
    · exact ((continuous_seaEnergy (d := d)).mul continuous_const).aestronglyMeasurable
    · filter_upwards [hae] with θ hθ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC θ (Ioc_subset_Icc_self hθ)) (norm_nonneg _)
  have h2 : Integrable
      (fun θ => ∑ k : Fin N, (occ k).indicator (fun t => t * mass (v k) - energy (v k)) θ)
      (rieszMeasure γ) := by
    refine integrable_finset_sum _ fun k _ => ?_
    refine (integrable_const (|mass (v k)| + |energy (v k)|)).mono' ?_ ?_
    · exact (((measurable_id.mul_const _).sub_const _).indicator (hocc k)).aestronglyMeasurable
    · filter_upwards [hae] with θ hθ
      by_cases hk : θ ∈ occ k
      · simp only [Set.indicator_of_mem hk, Real.norm_eq_abs]
        have hθ1 : |θ| ≤ 1 := by rw [abs_of_pos hθ.1]; exact hθ.2
        calc |θ * mass (v k) - energy (v k)|
            ≤ |θ * mass (v k)| + |energy (v k)| := abs_sub _ _
          _ = |θ| * |mass (v k)| + |energy (v k)| := by rw [abs_mul]
          _ ≤ 1 * |mass (v k)| + |energy (v k)| := by gcongr
          _ = |mass (v k)| + |energy (v k)| := by ring
      · simp [hk]
        positivity
  exact h1.sub h2

theorem integrable_locDens_prod {γ : ℝ} (hγ : 1 ≤ γ) (hd : 1 ≤ d) {Ω : Set (E d)} (hΩ : MeasurableSet Ω)
    (hvol : volume Ω ≠ ⊤) {N : ℕ} {v : Fin N → E d → ℂ} (hv : IsBessel Ω v) {occ : Fin N → Set ℝ}
    (hocc : ∀ k, MeasurableSet (occ k)) :
    Integrable (fun q : ℝ × E d => locDens q.1 Ω (occFam v occ q.1) q.2) ((rieszMeasure γ).prod volume) ∧
    Integrable (fun θ => famExcess θ Ω (occFam v occ θ)) (rieszMeasure γ) := by
  haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure hγ
  have hfam : Integrable (fun θ => famExcess θ Ω (occFam v occ θ)) (rieszMeasure γ) :=
    integrable_famExcess_occFam hγ v hocc
  refine ⟨?_, hfam⟩
  rw [integrable_prod_iff (measurable_locDens hd hΩ hvol hv hocc).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun θ =>
    (integral_locDens hd hΩ hvol (isBessel_occFam hv occ θ) θ).1, ?_⟩
  have h_eq : (fun θ => ∫ x, ‖locDens θ Ω (occFam v occ θ) x‖) =
      fun θ => famExcess θ Ω (occFam v occ θ) := by
    ext θ
    have hnn : ∀ x, ‖locDens θ Ω (occFam v occ θ) x‖ = locDens θ Ω (occFam v occ θ) x := fun x =>
      Real.norm_of_nonneg (locDens_nonneg hΩ hvol (isBessel_occFam hv occ θ) θ x)
    simp_rw [hnn]
    exact (integral_locDens hd hΩ hvol (isBessel_occFam hv occ θ) θ).2
  rw [h_eq]
  exact hfam

end OptimalBalls

end
