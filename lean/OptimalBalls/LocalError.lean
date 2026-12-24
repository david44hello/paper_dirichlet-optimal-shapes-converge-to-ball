-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.LocalDensity
public import OptimalBalls.LocalKernel

/-! # Localization of the excess: Lemma 2.2 of the paper -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-! ### Auxiliary lemmas -/

private lemma hasCompactSupport_norm_sq {F : Type*} [NormedAddCommGroup F]
    {u : E d → F} (hu : HasCompactSupport u) :
    HasCompactSupport (fun x => ‖u x‖ ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hu fun x hx =>
    subset_tsupport u fun h0 => hx (by simp [h0])

private lemma hasCompactSupport_sq {g : E d → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => g x ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hg fun x hx =>
    subset_tsupport g fun h0 => hx (by simp [h0])

private lemma hasCompactSupport_ofReal {g : E d → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => (g x : ℂ)) :=
  HasCompactSupport.of_support_subset_isCompact hg fun x hx =>
    subset_tsupport g fun h0 => hx (by simp [h0])

private lemma complex_ofReal_integral {μ : Measure (E d)} (g : E d → ℝ) :
    ((∫ x, g x ∂μ : ℝ) : ℂ) = ∫ x, (g x : ℂ) ∂μ := by
  have h : ∫ x, (algebraMap ℝ ℂ (g x)) ∂μ = algebraMap ℝ ℂ (∫ x, g x ∂μ) := integral_ofReal
  simpa using h.symm

private lemma integrable_of_test {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) :
    Integrable u :=
  hu.1.continuous.integrable_of_hasCompactSupport hu.2.1

private lemma memLp_two_of_test {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) :
    MemLp u 2 := by
  rw [memLp_two_iff_integrable_sq_norm hu.1.continuous.aestronglyMeasurable]
  exact (hu.1.continuous.norm.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_norm_sq hu.2.1)

private lemma exists_bound_of_continuous_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    {u : E d → F} (hc : Continuous u) (hs : HasCompactSupport u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖u x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport u
  · exact (hC x hx).trans (le_max_left _ _)
  · have h0 : u x = 0 := by
      by_contra hne
      exact hx (subset_tsupport u hne)
    simp [h0]

private lemma continuous_fourier {h : E d → ℂ} (h1 : Integrable h) :
    Continuous (𝓕 h) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ h1

private lemma continuous_fourierInv {h : E d → ℂ} (h1 : Integrable h) :
    Continuous (𝓕⁻ h) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (-innerSL ℝ).continuous₂ h1

private lemma vectorFourier_apply_of_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasureSpace V]
    {L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hL : ∀ ξ x, L ξ x = -inner ℝ ξ x)
    (h : V → ℂ) (x : V) :
    VectorFourier.fourierIntegral Real.fourierChar volume L h x =
      ∫ ξ, (Real.fourierChar (inner ℝ ξ x) : ℂ) * h ξ := by
  rw [VectorFourier.fourierIntegral]
  congr 1; ext ξ
  rw [hL ξ x, neg_neg, Circle.smul_def, smul_eq_mul]

private lemma fourierInv_apply (h : E d → ℂ) (x : E d) :
    𝓕⁻ h x = ∫ ξ, (Real.fourierChar (inner ℝ ξ x) : ℂ) * h ξ := by
  apply vectorFourier_apply_of_eq
  intro ξ y
  first | simp | (change -(innerSL ℝ ξ y) = -inner ℝ ξ y; simp) | (simp; rw [real_inner_comm])

private lemma norm_fourierInv_le {h : E d → ℂ} (x : E d) :
    ‖𝓕⁻ h x‖ ≤ ∫ ξ, ‖h ξ‖ := by
  rw [fourierInv_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1; ext ξ
  rw [norm_mul, Circle.norm_coe, one_mul]

private lemma conj_circle_coe (z : Circle) :
    starRingEnd ℂ (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := by
  have hz : (z : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num)
  apply mul_right_cancel₀ hz
  rw [Complex.conj_mul', Circle.norm_coe]
  have h1 : ((z⁻¹ : Circle) : ℂ) * (z : ℂ) = 1 := by
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  simp [h1]

private lemma fourierInv_translate (h : E d → ℂ) (q x : E d) :
    𝓕⁻ (fun ξ => h (ξ - q)) x = (Real.fourierChar (inner ℝ q x) : ℂ) * 𝓕⁻ h x := by
  rw [fourierInv_apply, fourierInv_apply, ← integral_const_mul]
  rw [← integral_add_right_eq_self (fun ξ => (Real.fourierChar (inner ℝ ξ x) : ℂ) * h (ξ - q)) q]
  congr 1; ext ξ
  rw [add_sub_cancel_right, inner_add_left, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

private lemma integrable_decay (n : ℕ) (hn : d < n) :
    Integrable (fun ξ : E d => (1 + ‖ξ‖) ^ (-(n : ℝ))) := by
  have hfin : (Module.finrank ℝ (E d) : ℝ) < (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast hn
  exact integrable_one_add_norm hfin

private lemma integrable_fourier_poly_mul {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d)))
    {g : E d → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    {C : ℝ} {k : ℕ} (hg_bound : ∀ ξ, ‖g ξ‖ ≤ C * (1 + ‖ξ‖) ^ k) :
    Integrable (fun ξ => 𝓕 u ξ * g ξ) := by
  obtain ⟨C₁, hC₁⟩ := fourier_decay hu (d + 1 + k)
  have hdom : Integrable (fun ξ : E d => (max C₁ 0 * max C 0) * (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
    (integrable_decay (d + 1) (Nat.lt_succ_self d)).const_mul _
  refine hdom.mono' ((continuous_fourier (integrable_of_test hu)).aestronglyMeasurable.mul hg_meas)
    (Eventually.of_forall fun ξ => ?_)
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ := by positivity
  have h1 : ‖𝓕 u ξ‖ ≤ max C₁ 0 * (1 + ‖ξ‖) ^ (-((d + 1 + k : ℕ) : ℝ)) :=
    (hC₁ ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le _))
  have h2 : ‖g ξ‖ ≤ max C 0 * (1 + ‖ξ‖) ^ k :=
    (hg_bound ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hpos.le _))
  rw [norm_mul]
  calc ‖𝓕 u ξ‖ * ‖g ξ‖
      ≤ (max C₁ 0 * (1 + ‖ξ‖) ^ (-((d + 1 + k : ℕ) : ℝ))) * (max C 0 * (1 + ‖ξ‖) ^ k) :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hpos.le _))
    _ = (max C₁ 0 * max C 0) * ((1 + ‖ξ‖) ^ (-((d + 1 + k : ℕ) : ℝ)) * (1 + ‖ξ‖) ^ (k : ℝ)) := by
        rw [Real.rpow_natCast]; ring
    _ = (max C₁ 0 * max C 0) * (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hpos]
        congr 2
        push_cast
        ring

private lemma integrable_fourier_of_test {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) :
    Integrable (𝓕 u) := by
  have h := integrable_fourier_poly_mul hu (g := fun _ => (1 : ℂ)) aestronglyMeasurable_const
    (C := 1) (k := 0) (fun ξ => by simp)
  simpa using h

private lemma memLp_two_fourier_of_test {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) :
    MemLp (𝓕 u) 2 :=
  (plancherel (integrable_of_test hu) (memLp_two_of_test hu)).1

private lemma fourierInv_fourier_test {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) :
    𝓕⁻ (𝓕 u) = u :=
  hu.1.continuous.fourierInv_fourier_eq (integrable_of_test hu) (integrable_fourier_of_test hu)

private lemma contDiff_of_ofReal_test {f : E d → ℝ}
    (hf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d))) : ContDiff ℝ ∞ f := by
  have h : f = fun x => Complex.reCLM (f x : ℂ) := by ext x; simp
  rw [h]
  exact Complex.reCLM.contDiff.comp hf.1

private lemma hasCompactSupport_of_ofReal_test {f : E d → ℝ}
    (hf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d))) : HasCompactSupport f := by
  have h : f = fun x => Complex.reCLM (f x : ℂ) := by ext x; simp
  rw [h]
  exact hf.2.1.comp_left (map_zero Complex.reCLM)

private lemma integrable_of_ofReal_test {f : E d → ℝ}
    (hf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d))) : Integrable f :=
  (contDiff_of_ofReal_test hf).continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_ofReal_test hf)

private lemma pd_ofReal {f : E d → ℝ} (hf : Differentiable ℝ f) (i : Fin d) (x : E d) :
    pd i (fun y => (f y : ℂ)) x = ((pd i f x : ℝ) : ℂ) := by
  unfold pd
  have h : fderiv ℝ (Complex.ofRealCLM ∘ f) x = Complex.ofRealCLM.comp (fderiv ℝ f x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv
  have h' : (fun y => (f y : ℂ)) = Complex.ofRealCLM ∘ f := rfl
  rw [h', h]
  rfl

private lemma pd_sum {ι : Type*} [Fintype ι] {u : ι → E d → ℝ} (hu : ∀ l, Differentiable ℝ (u l))
    (i : Fin d) (x : E d) :
    pd i (fun y => ∑ l, u l y) x = ∑ l, pd i (u l) x := by
  unfold pd
  rw [fderiv_fun_sum (fun l _ => hu l x)]
  simp [ContinuousLinearMap.sum_apply]

private lemma hasCompactSupport_pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E d → F} (hu : HasCompactSupport u) (i : Fin d) : HasCompactSupport (pd i u) := by
  refine HasCompactSupport.of_support_subset_isCompact hu ?_
  intro x hx
  by_contra hx'
  have h0 : u =ᶠ[𝓝 x] fun _ => (0 : F) := by
    filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx'] with y hy
    by_contra hy0
    exact hy (subset_tsupport u hy0)
  have hderiv : fderiv ℝ u x = 0 := by
    rw [h0.fderiv_eq]
    exact fderiv_const_apply (0 : F)
  exact hx (by simp [pd, hderiv])

private lemma pd_mem_testFunctions {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) (i : Fin d) :
    pd i u ∈ testFunctions (univ : Set (E d)) := by
  refine ⟨?_, hasCompactSupport_pd hu.2.1 i, subset_univ _⟩
  have h : pd i u = (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)) ∘ fderiv ℝ u := rfl
  rw [h]
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).contDiff.comp (hu.1.fderiv_right (m := ∞) (by simp))

private lemma pd_ofReal_mem_testFunctions {f : E d → ℝ}
    (hf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d))) (i : Fin d) :
    (fun x => ((pd i f x : ℝ) : ℂ)) ∈ testFunctions (univ : Set (E d)) := by
  have h : (fun x => ((pd i f x : ℝ) : ℂ)) = pd i (fun x => (f x : ℂ)) := by
    ext x; exact (pd_ofReal ((contDiff_of_ofReal_test hf).differentiable (by simp)) i x).symm
  rw [h]
  exact pd_mem_testFunctions hf i

private lemma norm_sq_ofReal_mem_testFunctions {u : E d → ℂ}
    (hu : u ∈ testFunctions (univ : Set (E d))) :
    (fun x => ((‖u x‖ ^ 2 : ℝ) : ℂ)) ∈ testFunctions (univ : Set (E d)) := by
  have h : (fun x => ((‖u x‖ ^ 2 : ℝ) : ℂ)) = fun x => Complex.conjCLE (u x) * u x := by
    ext x
    simp [Complex.conjCLE_apply, Complex.conj_mul', Complex.ofReal_pow]
  rw [h]
  refine ⟨(Complex.conjCLE.toContinuousLinearMap.contDiff.comp hu.1).mul hu.1,
    hu.2.1.mul_left, subset_univ _⟩

private lemma inner_eq_sum (x y : E d) : inner ℝ x y = ∑ i : Fin d, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

private lemma norm_sq_eq_sum (q : E d) : ‖q‖ ^ 2 = ∑ i : Fin d, (q i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  congr 1; ext i; ring

private lemma continuous_kin : Continuous (kin (d := d)) :=
  (continuous_const.mul continuous_norm).pow 2

private lemma continuous_gPlus (θ : ℝ) : Continuous (gPlus (d := d) θ) :=
  Real.continuous_sqrt.comp ((continuous_kin.sub continuous_const).max continuous_const)

private lemma continuous_gMinus (θ : ℝ) : Continuous (gMinus (d := d) θ) :=
  Real.continuous_sqrt.comp ((continuous_const.sub continuous_kin).max continuous_const)

private lemma gPlus_nonneg (θ : ℝ) (ξ : E d) : 0 ≤ gPlus θ ξ := Real.sqrt_nonneg _

private lemma gMinus_nonneg (θ : ℝ) (ξ : E d) : 0 ≤ gMinus θ ξ := Real.sqrt_nonneg _

private lemma gPlus_sq (θ : ℝ) (ξ : E d) : gPlus θ ξ ^ 2 = max (kin ξ - θ) 0 :=
  Real.sq_sqrt (le_max_right _ _)

private lemma gMinus_sq (θ : ℝ) (ξ : E d) : gMinus θ ξ ^ 2 = max (θ - kin ξ) 0 :=
  Real.sq_sqrt (le_max_right _ _)

private lemma gPlus_sq_sub_gMinus_sq (θ : ℝ) (ξ : E d) :
    gPlus θ ξ ^ 2 - gMinus θ ξ ^ 2 = kin ξ - θ := by
  rw [gPlus_sq, gMinus_sq]
  rcases le_total θ (kin ξ) with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

private lemma sqrt_le_one_add {a : ℝ} (ha : 0 ≤ a) : Real.sqrt a ≤ 1 + a :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

private lemma kin_nonneg (ξ : E d) : 0 ≤ kin ξ := sq_nonneg _

private lemma gPlus_le (θ : ℝ) (ξ : E d) :
    gPlus θ ξ ≤ (1 + |θ| + (2 * Real.pi) ^ 2) * (1 + ‖ξ‖) ^ 2 := by
  have h1 : gPlus θ ξ ≤ 1 + max (kin ξ - θ) 0 := sqrt_le_one_add (le_max_right _ _)
  have h2 : max (kin ξ - θ) 0 ≤ kin ξ + |θ| := by
    refine max_le ?_ (add_nonneg (kin_nonneg ξ) (abs_nonneg θ))
    have := neg_le_abs θ
    linarith
  have h3 : kin ξ ≤ (2 * Real.pi) ^ 2 * (1 + ‖ξ‖) ^ 2 := by
    have hn : 0 ≤ ‖ξ‖ := norm_nonneg ξ
    have : kin ξ = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by unfold kin; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have h4 : 1 ≤ (1 + ‖ξ‖) ^ 2 := by
    have hn : 0 ≤ ‖ξ‖ := norm_nonneg ξ
    nlinarith
  have h5 : 0 ≤ 1 + |θ| := by positivity
  nlinarith

private lemma gMinus_le (θ : ℝ) (ξ : E d) : gMinus θ ξ ≤ 1 + |θ| := by
  have h1 : gMinus θ ξ ≤ 1 + max (θ - kin ξ) 0 := sqrt_le_one_add (le_max_right _ _)
  have h2 : max (θ - kin ξ) 0 ≤ |θ| := by
    refine max_le ?_ (abs_nonneg θ)
    have := le_abs_self θ
    have := kin_nonneg ξ
    linarith
  linarith

private lemma hasCompactSupport_gMinus (θ : ℝ) : HasCompactSupport (gMinus (d := d) θ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E d) (|θ| + 1)) ?_
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h0 : 0 ≤ |θ| := abs_nonneg θ
  have hnorm : 1 < ‖ξ‖ := by linarith
  have hkin : θ ≤ kin ξ := by
    have hmul : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith
    have hsq : (|θ| + 1) ^ 2 < (2 * Real.pi * ‖ξ‖) ^ 2 := by nlinarith
    have habs : θ ≤ |θ| := le_abs_self θ
    unfold kin
    nlinarith
  have hzero : gMinus θ ξ = 0 := by
    unfold gMinus
    rw [max_eq_right (by linarith), Real.sqrt_zero]
  exact hξ hzero

private lemma integrable_gMinus_mul_fourier {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d)))
    (θ : ℝ) :
    Integrable (fun ξ => (gMinus θ ξ : ℂ) * 𝓕 u ξ) ∧ MemLp (fun ξ => (gMinus θ ξ : ℂ) * 𝓕 u ξ) 2 := by
  have hcont : Continuous (fun ξ => (gMinus θ ξ : ℂ) * 𝓕 u ξ) :=
    (Complex.continuous_ofReal.comp (continuous_gMinus θ)).mul (continuous_fourier (integrable_of_test hu))
  have hint : Integrable (fun ξ => (gMinus θ ξ : ℂ) * 𝓕 u ξ) := by
    have h := integrable_fourier_poly_mul hu (g := fun ξ => (gMinus θ ξ : ℂ))
      (Complex.continuous_ofReal.comp (continuous_gMinus θ)).aestronglyMeasurable
      (C := 1 + |θ|) (k := 0) (fun ξ => by
        simp only [Complex.norm_real, Real.norm_of_nonneg (gMinus_nonneg θ ξ), pow_zero, mul_one]
        exact gMinus_le θ ξ)
    exact h.congr (Eventually.of_forall fun ξ => mul_comm _ _)
  refine ⟨hint, ?_⟩
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  obtain ⟨C₀, hC₀⟩ := fourier_decay hu 0
  have hdom : Integrable (fun ξ => ((1 + |θ|) ^ 2 * max C₀ 0) * ‖𝓕 u ξ‖) :=
    (integrable_fourier_of_test hu).norm.const_mul _
  refine hdom.mono' (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  have hbound0 : ‖𝓕 u ξ‖ ≤ max C₀ 0 := by
    have := hC₀ ξ
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at this
    exact this.trans (le_max_left _ _)
  have hg : ‖(gMinus θ ξ : ℂ)‖ ≤ 1 + |θ| := by
    rw [Complex.norm_real, Real.norm_of_nonneg (gMinus_nonneg θ ξ)]
    exact gMinus_le θ ξ
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
  have hsq : ‖(gMinus θ ξ : ℂ)‖ ^ 2 ≤ (1 + |θ|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hg 2
  calc ‖(gMinus θ ξ : ℂ)‖ ^ 2 * ‖𝓕 u ξ‖ ^ 2
      = ‖(gMinus θ ξ : ℂ)‖ ^ 2 * ‖𝓕 u ξ‖ * ‖𝓕 u ξ‖ := by ring
    _ ≤ (1 + |θ|) ^ 2 * max C₀ 0 * ‖𝓕 u ξ‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul hsq hbound0 (norm_nonneg _) (sq_nonneg _)

private lemma integrable_gPlus_mul_fourier {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d)))
    (θ : ℝ) :
    Integrable (fun ξ => (gPlus θ ξ : ℂ) * 𝓕 u ξ) ∧ MemLp (fun ξ => (gPlus θ ξ : ℂ) * 𝓕 u ξ) 2 := by
  have hcont : Continuous (fun ξ => (gPlus θ ξ : ℂ) * 𝓕 u ξ) :=
    (Complex.continuous_ofReal.comp (continuous_gPlus θ)).mul (continuous_fourier (integrable_of_test hu))
  set B : ℝ := 1 + |θ| + (2 * Real.pi) ^ 2
  have hB : 0 ≤ B := by positivity
  have hint : Integrable (fun ξ => (gPlus θ ξ : ℂ) * 𝓕 u ξ) := by
    have h := integrable_fourier_poly_mul hu (g := fun ξ => (gPlus θ ξ : ℂ))
      (Complex.continuous_ofReal.comp (continuous_gPlus θ)).aestronglyMeasurable
      (C := B) (k := 2) (fun ξ => by
        rw [Complex.norm_real, Real.norm_of_nonneg (gPlus_nonneg θ ξ)]
        exact gPlus_le θ ξ)
    exact h.congr (Eventually.of_forall fun ξ => mul_comm _ _)
  refine ⟨hint, ?_⟩
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  obtain ⟨C₀, hC₀⟩ := fourier_decay hu 0
  have hpoly : Integrable (fun ξ => ‖𝓕 u ξ * (((1 + ‖ξ‖) ^ 4 : ℝ) : ℂ)‖) :=
    (integrable_fourier_poly_mul hu (g := fun ξ => (((1 + ‖ξ‖) ^ 4 : ℝ) : ℂ))
      ((Complex.continuous_ofReal.comp ((continuous_const.add continuous_norm).pow 4)).aestronglyMeasurable)
      (C := 1) (k := 4) (fun ξ => by
        rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) _), one_mul])).norm
  have hdom : Integrable (fun ξ => (B ^ 2 * max C₀ 0) * ‖𝓕 u ξ * (((1 + ‖ξ‖) ^ 4 : ℝ) : ℂ)‖) :=
    hpoly.const_mul _
  refine hdom.mono' (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  have hbound0 : ‖𝓕 u ξ‖ ≤ max C₀ 0 := by
    have := hC₀ ξ
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at this
    exact this.trans (le_max_left _ _)
  have hg : ‖(gPlus θ ξ : ℂ)‖ ≤ B * (1 + ‖ξ‖) ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (gPlus_nonneg θ ξ)]
    exact gPlus_le θ ξ
  have hsq : ‖(gPlus θ ξ : ℂ)‖ ^ 2 ≤ B ^ 2 * (1 + ‖ξ‖) ^ 4 := by
    calc ‖(gPlus θ ξ : ℂ)‖ ^ 2
        ≤ (B * (1 + ‖ξ‖) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
      _ = B ^ 2 * (1 + ‖ξ‖) ^ 4 := by ring
  have h4 : ‖(((1 + ‖ξ‖) ^ 4 : ℝ) : ℂ)‖ = (1 + ‖ξ‖) ^ 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) 4)]
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, norm_mul, h4]
  calc ‖(gPlus θ ξ : ℂ)‖ ^ 2 * ‖𝓕 u ξ‖ ^ 2
      = ‖(gPlus θ ξ : ℂ)‖ ^ 2 * ‖𝓕 u ξ‖ * ‖𝓕 u ξ‖ := by ring
    _ ≤ (B ^ 2 * (1 + ‖ξ‖) ^ 4) * max C₀ 0 * ‖𝓕 u ξ‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul hsq hbound0 (norm_nonneg _) (by positivity)
    _ = B ^ 2 * max C₀ 0 * (‖𝓕 u ξ‖ * (1 + ‖ξ‖) ^ 4) := by ring

private lemma integrable_fourier_bilin {f : E d → ℂ} (hf : f ∈ testFunctions (univ : Set (E d)))
    {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d)))
    {φ : E d → E d → ℂ} (hφ_cont : Continuous (Function.uncurry φ))
    {C : ℝ} {m k : ℕ} (hφ_bound : ∀ q ξ, ‖φ q ξ‖ ≤ C * (1 + ‖q‖) ^ m * (1 + ‖ξ‖) ^ k) :
    (∀ q, Integrable (fun ξ => (starRingEnd ℂ) (𝓕 u (ξ + q)) * 𝓕 u ξ * φ q ξ)) ∧
    Integrable (fun q => 𝓕 f q * ∫ ξ, (starRingEnd ℂ) (𝓕 u (ξ + q)) * 𝓕 u ξ * φ q ξ) := by
  obtain ⟨C₀, hC₀⟩ := fourier_decay hu 0
  have hbound0 : ∀ η, ‖𝓕 u η‖ ≤ max C₀ 0 := fun η => by
    have := hC₀ η
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at this
    exact this.trans (le_max_left _ _)
  have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have hC' : 0 ≤ max C 0 := le_max_right _ _
  have hfu_cont : Continuous (𝓕 u) := continuous_fourier (integrable_of_test hu)
  have hinner : ∀ q, Integrable (fun ξ => (starRingEnd ℂ) (𝓕 u (ξ + q)) * 𝓕 u ξ * φ q ξ) := by
    intro q
    have hg_cont : Continuous (fun ξ => (starRingEnd ℂ) (𝓕 u (ξ + q)) * φ q ξ) :=
      (Complex.conjCLE.continuous.comp (hfu_cont.comp (continuous_id.add continuous_const))).mul
        (hφ_cont.comp (continuous_const.prodMk continuous_id))
    have h := integrable_fourier_poly_mul hu hg_cont.aestronglyMeasurable
      (C := max C₀ 0 * max C 0 * (1 + ‖q‖) ^ m) (k := k) (fun ξ => by
        rw [norm_mul, Complex.norm_conj]
        have h1 : ‖𝓕 u (ξ + q)‖ ≤ max C₀ 0 := hbound0 (ξ + q)
        have h2 : ‖φ q ξ‖ ≤ max C 0 * (1 + ‖q‖) ^ m * (1 + ‖ξ‖) ^ k :=
          (hφ_bound q ξ).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by positivity) _))
            (pow_nonneg (by positivity) _))
        calc ‖𝓕 u (ξ + q)‖ * ‖φ q ξ‖
            ≤ max C₀ 0 * (max C 0 * (1 + ‖q‖) ^ m * (1 + ‖ξ‖) ^ k) :=
              mul_le_mul h1 h2 (norm_nonneg _) hC0
          _ = max C₀ 0 * max C 0 * (1 + ‖q‖) ^ m * (1 + ‖ξ‖) ^ k := by ring)
    exact h.congr (Eventually.of_forall fun ξ => by ring)
  refine ⟨hinner, ?_⟩
  have hpoly_int : Integrable (fun ξ : E d => ‖𝓕 u ξ‖ * (1 + ‖ξ‖) ^ k) := by
    have h := (integrable_fourier_poly_mul hu (g := fun ξ => (((1 + ‖ξ‖) ^ k : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp ((continuous_const.add continuous_norm).pow k)).aestronglyMeasurable
      (C := 1) (k := k) (fun ξ => by
        rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) _), one_mul])).norm
    refine h.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
  have hjoint_cont : Continuous (Function.uncurry fun q ξ =>
      (starRingEnd ℂ) (𝓕 u (ξ + q)) * 𝓕 u ξ * φ q ξ) := by
    have h1 : Continuous (fun p : E d × E d => (starRingEnd ℂ) (𝓕 u (p.2 + p.1))) :=
      Complex.conjCLE.continuous.comp (hfu_cont.comp (continuous_snd.add continuous_fst))
    have h2 : Continuous (fun p : E d × E d => 𝓕 u p.2) := hfu_cont.comp continuous_snd
    exact (h1.mul h2).mul hφ_cont
  have hmeas_int : AEStronglyMeasurable
      (fun q => ∫ ξ, (starRingEnd ℂ) (𝓕 u (ξ + q)) * 𝓕 u ξ * φ q ξ) volume :=
    hjoint_cont.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  set Iu : ℝ := ∫ ξ : E d, ‖𝓕 u ξ‖ * (1 + ‖ξ‖) ^ k
  have hIu : 0 ≤ Iu := integral_nonneg fun ξ => mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _)
  refine integrable_fourier_poly_mul hf hmeas_int (C := max C₀ 0 * max C 0 * Iu) (k := m) (fun q => ?_)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∫ ξ, ‖(starRingEnd ℂ) (𝓕 u (ξ + q)) * 𝓕 u ξ * φ q ξ‖
      ≤ ∫ ξ, (max C₀ 0 * max C 0 * (1 + ‖q‖) ^ m) * (‖𝓕 u ξ‖ * (1 + ‖ξ‖) ^ k) := by
    refine integral_mono (hinner q).norm (hpoly_int.const_mul _) fun ξ => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have h1 : ‖𝓕 u (ξ + q)‖ ≤ max C₀ 0 := hbound0 (ξ + q)
    have h2 : ‖φ q ξ‖ ≤ max C 0 * (1 + ‖q‖) ^ m * (1 + ‖ξ‖) ^ k :=
      (hφ_bound q ξ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by positivity) _))
        (pow_nonneg (by positivity) _))
    calc ‖𝓕 u (ξ + q)‖ * ‖𝓕 u ξ‖ * ‖φ q ξ‖
        ≤ max C₀ 0 * ‖𝓕 u ξ‖ * (max C 0 * (1 + ‖q‖) ^ m * (1 + ‖ξ‖) ^ k) := by
          refine mul_le_mul ?_ h2 (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = (max C₀ 0 * max C 0 * (1 + ‖q‖) ^ m) * (‖𝓕 u ξ‖ * (1 + ‖ξ‖) ^ k) := by ring
  refine hle.trans_eq ?_
  rw [integral_const_mul]
  ring

private lemma integral_pd_mul_eq_neg {g h : E d → ℝ}
    (hg : (fun x => (g x : ℂ)) ∈ testFunctions (univ : Set (E d)))
    (hh : (fun x => (h x : ℂ)) ∈ testFunctions (univ : Set (E d))) (i : Fin d) :
    ∫ x, (g x : ℂ) * ((pd i h x : ℝ) : ℂ) = - ∫ x, ((pd i g x : ℝ) : ℂ) * (h x : ℂ) := by
  let gc : E d → ℂ := fun x => (g x : ℂ)
  let hc : E d → ℂ := fun x => (h x : ℂ)
  have hpdg : pd i gc = fun x => ((pd i g x : ℝ) : ℂ) := by
    ext x; exact pd_ofReal ((contDiff_of_ofReal_test hg).differentiable (by simp)) i x
  have hpdh : pd i hc = fun x => ((pd i h x : ℝ) : ℂ) := by
    ext x; exact pd_ofReal ((contDiff_of_ofReal_test hh).differentiable (by simp)) i x
  have h1 : ∫ x, (g x : ℂ) * ((pd i h x : ℝ) : ℂ) = ip gc (pd i hc) := by
    simp [ip, gc, hpdh]
  have h2 : ∫ x, ((pd i g x : ℝ) : ℂ) * (h x : ℂ) = ip (pd i gc) hc := by
    simp [ip, hc, hpdg]
  rw [h1, h2,
    ← parseval (integrable_of_test hg) (memLp_two_of_test hg)
      (integrable_of_test (pd_mem_testFunctions hh i)) (memLp_two_of_test (pd_mem_testFunctions hh i)),
    ← parseval (integrable_of_test (pd_mem_testFunctions hg i)) (memLp_two_of_test (pd_mem_testFunctions hg i))
      (integrable_of_test hh) (memLp_two_of_test hh)]
  simp only [ip, ← integral_neg]
  congr 1; ext ξ
  rw [fourier_pd hg i ξ, fourier_pd hh i ξ]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

private lemma integrable_sea_prod {f : E d → ℝ}
    (hf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d)))
    {Ω : Set (E d)} (hvol : volume Ω ≠ ⊤) (θ : ℝ) :
    Integrable (fun p : E d × E d =>
      f p.1 * ‖𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ)) (p.1 - p.2)‖ ^ 2)
      (volume.prod (volume.restrict Ω)) := by
  let gc : E d → ℂ := fun ξ => (gMinus θ ξ : ℂ)
  have hgc_cont : Continuous gc := Complex.continuous_ofReal.comp (continuous_gMinus θ)
  have hgc_supp : HasCompactSupport gc := hasCompactSupport_ofReal (hasCompactSupport_gMinus θ)
  have hgc_int : Integrable gc := hgc_cont.integrable_of_hasCompactSupport hgc_supp
  have hw_cont : Continuous (𝓕⁻ gc) := continuous_fourierInv hgc_int
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvol⟩
  set Mw : ℝ := ∫ ξ, ‖gc ξ‖
  have hMw : 0 ≤ Mw := integral_nonneg fun ξ => norm_nonneg _
  have hdom : Integrable (fun p : E d × E d => (‖f p.1‖ * Mw ^ 2) * (1 : ℝ))
      (volume.prod (volume.restrict Ω)) :=
    ((integrable_of_ofReal_test hf).norm.mul_const (Mw ^ 2)).mul_prod (integrable_const (1 : ℝ))
  have hcont : Continuous (fun p : E d × E d => f p.1 * ‖𝓕⁻ gc (p.1 - p.2)‖ ^ 2) :=
    ((contDiff_of_ofReal_test hf).continuous.comp continuous_fst).mul
      ((hw_cont.comp (continuous_fst.sub continuous_snd)).norm.pow 2)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [mul_one, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierInv_le (p.1 - p.2)) 2) (norm_nonneg _)

private lemma qWeight_le (q : E d) : qWeight q ≤ 1 + kin q := by
  unfold qWeight
  set k : ℝ := 2 * Real.pi * ‖q‖
  have hk_nonneg : 0 ≤ k := by positivity
  have hkin : kin q = k ^ 2 := rfl
  rw [hkin]
  by_cases hk0 : k = 0
  · simp [hk0]
  · have hkpos : 0 < k := lt_of_le_of_ne hk_nonneg (Ne.symm hk0)
    by_cases hk1 : 1 ≤ k
    · have hk2 : 1 ≤ k ^ 2 := by nlinarith
      simp [min_eq_right hk1, min_eq_right hk2]
    · push Not at hk1
      have hk2 : k ^ 2 ≤ 1 := by nlinarith
      rw [min_eq_left hk1.le, min_eq_left hk2]
      have hlog : Real.log (1 / k) ≤ 1 / k - 1 :=
        Real.log_le_sub_one_of_pos (div_pos one_pos hkpos)
      have h1 : k ^ 2 * (1 + Real.log (1 / k) + k ^ 2) ≤ k ^ 2 * (1 + (1 / k - 1) + k ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg k)
      have h2 : k ^ 2 * (1 + (1 / k - 1) + k ^ 2) = k + k ^ 2 * k ^ 2 := by
        field_simp
        ring
      nlinarith

private lemma measurable_qWeight : Measurable (qWeight (d := d)) := by
  unfold qWeight
  have hkin : Measurable (kin (d := d)) := continuous_kin.measurable
  have hk : Measurable (fun q : E d => 2 * Real.pi * ‖q‖) :=
    (continuous_const.mul continuous_norm).measurable
  exact (hkin.min measurable_const).mul
    ((measurable_const.add (Real.measurable_log.comp
      (measurable_const.div (hk.min measurable_const)))).add hkin)

private lemma integrable_fourier_mul_qWeight {f : E d → ℝ}
    (hf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d))) :
    Integrable (fun q : E d => ‖𝓕 (fun x => (f x : ℂ)) q‖ * qWeight q) := by
  have h := (integrable_fourier_poly_mul hf
    (g := fun q => (qWeight q : ℂ))
    (Complex.continuous_ofReal.measurable.comp measurable_qWeight).aestronglyMeasurable
    (C := 1 + (2 * Real.pi) ^ 2) (k := 2) (fun q => by
      rw [Complex.norm_real, Real.norm_of_nonneg (qWeight_nonneg q)]
      have h1 : qWeight q ≤ 1 + kin q := qWeight_le q
      have h2 : kin q = (2 * Real.pi) ^ 2 * ‖q‖ ^ 2 := by unfold kin; ring
      have hn : 0 ≤ ‖q‖ := norm_nonneg q
      nlinarith)).norm
  refine h.congr (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (qWeight_nonneg q)]

private lemma qWeight_neg (q : E d) : qWeight (-q) = qWeight q := by
  simp [qWeight, kin, norm_neg]

private lemma integrable_fourier_mul_gMinus_diff {f : E d → ℝ}
    (hf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d))) (θ : ℝ) :
    Integrable (fun q : E d => ‖𝓕 (fun x => (f x : ℂ)) q‖ *
      ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2) := by
  let g := gMinus (d := d) θ
  have hg_cont : Continuous g := continuous_gMinus θ
  have hg_sq_int : Integrable (fun ξ => g ξ ^ 2) :=
    (hg_cont.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq (hasCompactSupport_gMinus θ))
  have hjoint_cont : Continuous (Function.uncurry fun q ξ : E d => (g (ξ + q) - g ξ) ^ 2) :=
    ((hg_cont.comp (continuous_snd.add continuous_fst)).sub (hg_cont.comp continuous_snd)).pow 2
  have hmeas : AEStronglyMeasurable (fun q => ∫ ξ : E d, (g (ξ + q) - g ξ) ^ 2) volume :=
    hjoint_cont.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have hfc_int : Integrable (𝓕 (fun x => (f x : ℂ))) := integrable_fourier_of_test hf
  have hdom : Integrable (fun q : E d => (4 * ∫ ξ : E d, g ξ ^ 2) * ‖𝓕 (fun x => (f x : ℂ)) q‖) :=
    hfc_int.norm.const_mul _
  refine hdom.mono' (hfc_int.norm.aestronglyMeasurable.mul hmeas) (Eventually.of_forall fun q => ?_)
  have hnn : 0 ≤ ∫ ξ : E d, (g (ξ + q) - g ξ) ^ 2 := integral_nonneg fun ξ => sq_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hnn)]
  have hle : ∫ ξ : E d, (g (ξ + q) - g ξ) ^ 2 ≤ 4 * ∫ ξ : E d, g ξ ^ 2 := by
    have hdiff_int : Integrable (fun ξ : E d => (g (ξ + q) - g ξ) ^ 2) := by
      have hdom2 : Integrable (fun ξ : E d => 2 * g (ξ + q) ^ 2 + 2 * g ξ ^ 2) :=
        ((hg_sq_int.comp_add_right q).const_mul 2).add (hg_sq_int.const_mul 2)
      refine hdom2.mono'
        (((hg_cont.comp (continuous_id.add continuous_const)).sub hg_cont).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (g (ξ + q) + g ξ)]
    calc ∫ ξ : E d, (g (ξ + q) - g ξ) ^ 2
        ≤ ∫ ξ : E d, (2 * g (ξ + q) ^ 2 + 2 * g ξ ^ 2) :=
          integral_mono hdiff_int (((hg_sq_int.comp_add_right q).const_mul 2).add (hg_sq_int.const_mul 2))
            fun ξ => by nlinarith [sq_nonneg (g (ξ + q) + g ξ)]
      _ = 2 * (∫ ξ : E d, g (ξ + q) ^ 2) + 2 * (∫ ξ : E d, g ξ ^ 2) := by
          rw [integral_add ((hg_sq_int.comp_add_right q).const_mul 2) (hg_sq_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ = 4 * ∫ ξ : E d, g ξ ^ 2 := by
          rw [integral_add_right_eq_self (fun ξ => g ξ ^ 2) q]; ring
  calc ‖𝓕 (fun x => (f x : ℂ)) q‖ * ∫ ξ : E d, (g (ξ + q) - g ξ) ^ 2
      ≤ ‖𝓕 (fun x => (f x : ℂ)) q‖ * (4 * ∫ ξ : E d, g ξ ^ 2) :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = (4 * ∫ ξ : E d, g ξ ^ 2) * ‖𝓕 (fun x => (f x : ℂ)) q‖ := mul_comm _ _

/-! ### Main theorems -/

/-- The integral of `f |𝓕⁻ h|²` in momentum space. -/
theorem integral_mul_norm_sq {f : E d → ℂ} (hf : f ∈ testFunctions (univ : Set (E d))) {h : E d → ℂ}
    (h1 : Integrable h) (h2 : MemLp h 2) :
    ∫ x, f x * (‖𝓕⁻ h x‖ ^ 2 : ℝ) = ∫ q, 𝓕 f q * ∫ ξ, (starRingEnd ℂ) (h (ξ + q)) * h ξ := by
  let w : E d → ℂ := 𝓕⁻ h
  have hw_cont : Continuous w := continuous_fourierInv h1
  have hw_l2 : MemLp w 2 := (plancherel_inv h1 h2).1
  have hw_sq_int : Integrable (fun x => ‖w x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hw_cont.aestronglyMeasurable).mp hw_l2
  have hff_int : Integrable (𝓕 f) := integrable_fourier_of_test hf
  have hff_cont : Continuous (𝓕 f) := continuous_fourier (integrable_of_test hf)
  have hinv : ∀ x, f x = ∫ q, (Real.fourierChar (inner ℝ q x) : ℂ) * 𝓕 f q := by
    intro x
    have := congr_fun (fourierInv_fourier_test hf) x
    rw [← this, fourierInv_apply]
  have hprod_int : Integrable (Function.uncurry fun x q : E d =>
      ((Real.fourierChar (inner ℝ q x) : ℂ) * 𝓕 f q) * ((‖w x‖ ^ 2 : ℝ) : ℂ))
      (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry fun x q : E d =>
        ((Real.fourierChar (inner ℝ q x) : ℂ) * 𝓕 f q) * ((‖w x‖ ^ 2 : ℝ) : ℂ)) :=
      (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_inner.comp (continuous_snd.prodMk continuous_fst)))).mul
        (hff_cont.comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp ((hw_cont.comp continuous_fst).norm.pow 2)))
    refine (hw_sq_int.mul_prod hff_int.norm).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    change ‖((Real.fourierChar (inner ℝ p.2 p.1) : ℂ) * 𝓕 f p.2) * ((‖w p.1‖ ^ 2 : ℝ) : ℂ)‖
      ≤ ‖w p.1‖ ^ 2 * ‖𝓕 f p.2‖
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  calc ∫ x, f x * ((‖w x‖ ^ 2 : ℝ) : ℂ)
      = ∫ x, (∫ q, (Real.fourierChar (inner ℝ q x) : ℂ) * 𝓕 f q) * ((‖w x‖ ^ 2 : ℝ) : ℂ) := by
        congr 1; ext x; rw [hinv x]
    _ = ∫ x, ∫ q, ((Real.fourierChar (inner ℝ q x) : ℂ) * 𝓕 f q) * ((‖w x‖ ^ 2 : ℝ) : ℂ) := by
        congr 1; ext x; rw [← integral_mul_const]
    _ = ∫ q, ∫ x, ((Real.fourierChar (inner ℝ q x) : ℂ) * 𝓕 f q) * ((‖w x‖ ^ 2 : ℝ) : ℂ) :=
        MeasureTheory.integral_integral_swap hprod_int
    _ = ∫ q, 𝓕 f q * ∫ ξ, (starRingEnd ℂ) (h (ξ + q)) * h ξ := by
        congr 1; ext q
        have hstep : ∫ x, ((Real.fourierChar (inner ℝ q x) : ℂ) * 𝓕 f q) * ((‖w x‖ ^ 2 : ℝ) : ℂ)
            = 𝓕 f q * ip (𝓕⁻ h) (𝓕⁻ (fun ξ => h (ξ - q))) := by
          rw [ip, ← integral_const_mul]
          congr 1; ext x
          rw [fourierInv_translate h q x]
          have hnorm : ((‖w x‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) (w x) * w x := by
            rw [Complex.conj_mul', Complex.ofReal_pow]
          rw [hnorm]
          change ((Real.fourierChar (inner ℝ q x) : ℂ) * 𝓕 f q) * ((starRingEnd ℂ) (w x) * w x)
            = 𝓕 f q * ((starRingEnd ℂ) (w x) * ((Real.fourierChar (inner ℝ q x) : ℂ) * w x))
          ring
        rw [hstep, parseval_inv h1 h2 (h1.comp_sub_right q)
          (h2.comp_measurePreserving (measurePreserving_sub_right volume q))]
        congr 1
        unfold ip
        rw [← integral_add_right_eq_self (fun ξ => (starRingEnd ℂ) (h ξ) * h (ξ - q)) q]
        congr 1; ext ξ
        rw [add_sub_cancel_right]

/-- The commutator formula for one test function `u`. -/
theorem commutator_formula {f : E d → ℝ} (hf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d)))
    {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) (θ : ℝ) :
    (((∫ x, f x * ‖filt (gPlus θ) u x‖ ^ 2) - (∫ x, f x * ‖filt (gMinus θ) u x‖ ^ 2)
      - ∫ x, (f x * (gradSq u x - θ * ‖u x‖ ^ 2) + 1 / 2 * ∑ i, pd i f x * pd i (fun y => ‖u y‖ ^ 2) x) : ℝ) : ℂ)
    = -(1 / 2) * ∫ q, 𝓕 (fun x => (f x : ℂ)) q * ∫ ξ, (starRingEnd ℂ) (𝓕 u (ξ + q)) * 𝓕 u ξ *
        (((gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 - (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 : ℝ) : ℂ) := by
  let fc : E d → ℂ := fun x => (f x : ℂ)
  let K : E d → E d → ℂ := fun q ξ => (starRingEnd ℂ) (𝓕 u (ξ + q)) * 𝓕 u ξ
  have hf_cont : Continuous f := (contDiff_of_ofReal_test hf).continuous
  have hf_supp : HasCompactSupport f := hasCompactSupport_of_ofReal_test hf
  have hf_diff : Differentiable ℝ f := (contDiff_of_ofReal_test hf).differentiable (by simp)
  have hu_sq_test : (fun y => ((‖u y‖ ^ 2 : ℝ) : ℂ)) ∈ testFunctions (univ : Set (E d)) :=
    norm_sq_ofReal_mem_testFunctions hu
  -- Step 1: Rewrite the first two terms via `integral_mul_norm_sq`
  have hgp_l : Integrable (fun ξ => (gPlus θ ξ : ℂ) * 𝓕 u ξ) ∧
      MemLp (fun ξ => (gPlus θ ξ : ℂ) * 𝓕 u ξ) 2 := integrable_gPlus_mul_fourier hu θ
  have hgm_l : Integrable (fun ξ => (gMinus θ ξ : ℂ) * 𝓕 u ξ) ∧
      MemLp (fun ξ => (gMinus θ ξ : ℂ) * 𝓕 u ξ) 2 := integrable_gMinus_mul_fourier hu θ
  have hT1 : ((∫ x, f x * ‖filt (gPlus θ) u x‖ ^ 2 : ℝ) : ℂ)
      = ∫ q, 𝓕 fc q * ∫ ξ, K q ξ * ((gPlus θ (ξ + q) * gPlus θ ξ : ℝ) : ℂ) := by
    rw [complex_ofReal_integral]
    have h := integral_mul_norm_sq hf hgp_l.1 hgp_l.2
    have hlhs : (∫ x, ((f x * ‖filt (gPlus θ) u x‖ ^ 2 : ℝ) : ℂ))
        = ∫ x, fc x * ((‖𝓕⁻ (fun ξ => (gPlus θ ξ : ℂ) * 𝓕 u ξ) x‖ ^ 2 : ℝ) : ℂ) := by
      congr 1; ext x; simp [filt, fc]
    rw [hlhs, h]
    congr 1; ext q; congr 1; congr 1; ext ξ
    simp only [K, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hT2 : ((∫ x, f x * ‖filt (gMinus θ) u x‖ ^ 2 : ℝ) : ℂ)
      = ∫ q, 𝓕 fc q * ∫ ξ, K q ξ * ((gMinus θ (ξ + q) * gMinus θ ξ : ℝ) : ℂ) := by
    rw [complex_ofReal_integral]
    have h := integral_mul_norm_sq hf hgm_l.1 hgm_l.2
    have hlhs : (∫ x, ((f x * ‖filt (gMinus θ) u x‖ ^ 2 : ℝ) : ℂ))
        = ∫ x, fc x * ((‖𝓕⁻ (fun ξ => (gMinus θ ξ : ℂ) * 𝓕 u ξ) x‖ ^ 2 : ℝ) : ℂ) := by
      congr 1; ext x; simp [filt, fc]
    rw [hlhs, h]
    congr 1; ext q; congr 1; congr 1; ext ξ
    simp only [K, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  -- Step 2: Split the third integral
  have h_grad_int : ∀ i : Fin d, Integrable (fun x => f x * ‖pd i u x‖ ^ 2) := fun i =>
    (hf_cont.mul ((pd_mem_testFunctions hu i).1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      hf_supp.mul_right
  have h_mass_int : Integrable (fun x => f x * ‖u x‖ ^ 2) :=
    (hf_cont.mul (hu.1.continuous.norm.pow 2)).integrable_of_hasCompactSupport hf_supp.mul_right
  have h_ibp_int : ∀ i : Fin d, Integrable (fun x => pd i f x * pd i (fun y => ‖u y‖ ^ 2) x) := fun i =>
    ((contDiff_of_ofReal_test (pd_ofReal_mem_testFunctions hf i)).continuous.mul
      (contDiff_of_ofReal_test (pd_ofReal_mem_testFunctions hu_sq_test i)).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_ofReal_test (pd_ofReal_mem_testFunctions hf i)).mul_right
  have hT3_split : ((∫ x, (f x * (gradSq u x - θ * ‖u x‖ ^ 2)
      + 1 / 2 * ∑ i, pd i f x * pd i (fun y => ‖u y‖ ^ 2) x) : ℝ) : ℂ)
      = (∑ i : Fin d, ∫ x, fc x * ((‖pd i u x‖ ^ 2 : ℝ) : ℂ))
        - (θ : ℂ) * (∫ x, fc x * ((‖u x‖ ^ 2 : ℝ) : ℂ))
        + (1 / 2 : ℂ) * ∑ i : Fin d, ∫ x, ((pd i f x : ℝ) : ℂ) * ((pd i (fun y => ‖u y‖ ^ 2) x : ℝ) : ℂ) := by
    have hsplit : (fun x => f x * (gradSq u x - θ * ‖u x‖ ^ 2)
        + 1 / 2 * ∑ i, pd i f x * pd i (fun y => ‖u y‖ ^ 2) x)
        = (fun x => ((∑ i, f x * ‖pd i u x‖ ^ 2) - θ * (f x * ‖u x‖ ^ 2))
          + 1 / 2 * ∑ i, pd i f x * pd i (fun y => ‖u y‖ ^ 2) x) := by
      ext x; unfold gradSq; rw [mul_sub, Finset.mul_sum]; ring
    have hgrad_sum_int : Integrable (fun x => ∑ i, f x * ‖pd i u x‖ ^ 2) :=
      integrable_finset_sum _ fun i _ => h_grad_int i
    have hmass_θ_int : Integrable (fun x => θ * (f x * ‖u x‖ ^ 2)) :=
      h_mass_int.const_mul θ
    have hgrad_sub_int : Integrable (fun x => (∑ i, f x * ‖pd i u x‖ ^ 2) - θ * (f x * ‖u x‖ ^ 2)) :=
      hgrad_sum_int.sub hmass_θ_int
    have hibp_sum_int : Integrable (fun x => ∑ i, pd i f x * pd i (fun y => ‖u y‖ ^ 2) x) :=
      integrable_finset_sum _ fun i _ => h_ibp_int i
    have hibp_half_int : Integrable (fun x => 1 / 2 * ∑ i, pd i f x * pd i (fun y => ‖u y‖ ^ 2) x) :=
      hibp_sum_int.const_mul (1 / 2)
    rw [hsplit, integral_add hgrad_sub_int hibp_half_int,
      integral_sub hgrad_sum_int hmass_θ_int,
      integral_finset_sum _ (fun i _ => h_grad_int i),
      integral_const_mul, integral_const_mul,
      integral_finset_sum _ (fun i _ => h_ibp_int i)]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, complex_ofReal_integral]
    rfl
  -- Step 3: Evaluate each piece of the third integral in momentum space
  have hT3_grad_i : ∀ i : Fin d,
      ∫ x, fc x * ((‖pd i u x‖ ^ 2 : ℝ) : ℂ)
        = ∫ q, 𝓕 fc q * ∫ ξ, K q ξ * (((2 * Real.pi) ^ 2 * (ξ + q) i * ξ i : ℝ) : ℂ) := by
    intro i
    have hpd_u : pd i u ∈ testFunctions (univ : Set (E d)) := pd_mem_testFunctions hu i
    have hinv_pd : pd i u = 𝓕⁻ (𝓕 (pd i u)) := (fourierInv_fourier_test hpd_u).symm
    have h := integral_mul_norm_sq hf (integrable_fourier_of_test hpd_u) (memLp_two_fourier_of_test hpd_u)
    rw [← hinv_pd] at h
    rw [h]
    congr 1; ext q; congr 1; congr 1; ext ξ
    rw [fourier_pd hu i (ξ + q), fourier_pd hu i ξ]
    simp only [K, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -((2 * ↑Real.pi * ↑((ξ + q) i) * (2 * ↑Real.pi * ↑(ξ i)) *
      (starRingEnd ℂ) (𝓕 u (ξ + q)) * 𝓕 u ξ) * hI)
  have hT3_mass : ∫ x, fc x * ((‖u x‖ ^ 2 : ℝ) : ℂ) = ∫ q, 𝓕 fc q * ∫ ξ, K q ξ * (1 : ℂ) := by
    have hinv_u : u = 𝓕⁻ (𝓕 u) := (fourierInv_fourier_test hu).symm
    have h := integral_mul_norm_sq hf (integrable_fourier_of_test hu) (memLp_two_fourier_of_test hu)
    rw [← hinv_u] at h
    rw [h]
    simp [K, fc]
  have hT3_ibp_i : ∀ i : Fin d,
      (1 / 2 : ℂ) * ∫ x, ((pd i f x : ℝ) : ℂ) * ((pd i (fun y => ‖u y‖ ^ 2) x : ℝ) : ℂ)
        = ∫ q, 𝓕 fc q * ∫ ξ, K q ξ * ((1 / 2 * (2 * Real.pi * q i) ^ 2 : ℝ) : ℂ) := by
    intro i
    have hpdf : (fun x => ((pd i f x : ℝ) : ℂ)) ∈ testFunctions (univ : Set (E d)) :=
      pd_ofReal_mem_testFunctions hf i
    have hpd2f : (fun x => ((pd i (pd i f) x : ℝ) : ℂ)) ∈ testFunctions (univ : Set (E d)) :=
      pd_ofReal_mem_testFunctions hpdf i
    rw [integral_pd_mul_eq_neg hpdf hu_sq_test i]
    have hinv_u : u = 𝓕⁻ (𝓕 u) := (fourierInv_fourier_test hu).symm
    have h := integral_mul_norm_sq hpd2f (integrable_fourier_of_test hu) (memLp_two_fourier_of_test hu)
    rw [← hinv_u] at h
    rw [h, ← integral_neg, ← integral_const_mul]
    congr 1; ext q
    have hpd_eq1 : (fun x => ((pd i f x : ℝ) : ℂ)) = pd i fc := by
      ext x; exact (pd_ofReal hf_diff i x).symm
    have hpd_eq2 : (fun x => ((pd i (pd i f) x : ℝ) : ℂ)) = pd i (pd i fc) := by
      ext x
      rw [← hpd_eq1]
      exact (pd_ofReal ((contDiff_of_ofReal_test hpdf).differentiable (by simp)) i x).symm
    rw [hpd_eq2, fourier_pd (pd_mem_testFunctions hf i) i q, fourier_pd hf i q, integral_mul_const]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    simp only [K, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_pow]
    linear_combination -((1 / 2 : ℂ) * (2 * ↑Real.pi * ↑(q i)) ^ 2 * 𝓕 fc q *
      (∫ ξ, (starRingEnd ℂ) (𝓕 u (ξ + q)) * 𝓕 u ξ) * hI)
  -- Step 4: Integrability of all 5 bilinear Fourier terms
  have hB1 := integrable_fourier_bilin hf hu
    (φ := fun q ξ => ((gPlus θ (ξ + q) * gPlus θ ξ : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp
      (((continuous_gPlus θ).comp (continuous_snd.add continuous_fst)).mul
        ((continuous_gPlus θ).comp continuous_snd)))
    (C := (1 + |θ| + (2 * Real.pi) ^ 2) ^ 2) (m := 2) (k := 4) (fun q ξ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (gPlus_nonneg θ _) (gPlus_nonneg θ _))]
      have h1 := gPlus_le θ (ξ + q)
      have h2 := gPlus_le θ ξ
      have h3 : (1 + ‖ξ + q‖) ^ 2 ≤ (1 + ‖q‖) ^ 2 * (1 + ‖ξ‖) ^ 2 := by
        have htri : 1 + ‖ξ + q‖ ≤ (1 + ‖q‖) * (1 + ‖ξ‖) := by
          have := norm_add_le ξ q
          have := norm_nonneg ξ
          have := norm_nonneg q
          nlinarith
        calc (1 + ‖ξ + q‖) ^ 2
            ≤ ((1 + ‖q‖) * (1 + ‖ξ‖)) ^ 2 := pow_le_pow_left₀ (by positivity) htri 2
          _ = (1 + ‖q‖) ^ 2 * (1 + ‖ξ‖) ^ 2 := mul_pow _ _ 2
      have hB : 0 ≤ 1 + |θ| + (2 * Real.pi) ^ 2 := by positivity
      calc gPlus θ (ξ + q) * gPlus θ ξ
          ≤ ((1 + |θ| + (2 * Real.pi) ^ 2) * (1 + ‖ξ + q‖) ^ 2) *
              ((1 + |θ| + (2 * Real.pi) ^ 2) * (1 + ‖ξ‖) ^ 2) :=
            mul_le_mul h1 h2 (gPlus_nonneg _ _) (by positivity)
        _ ≤ ((1 + |θ| + (2 * Real.pi) ^ 2) * ((1 + ‖q‖) ^ 2 * (1 + ‖ξ‖) ^ 2)) *
              ((1 + |θ| + (2 * Real.pi) ^ 2) * (1 + ‖ξ‖) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left h3 hB
        _ = (1 + |θ| + (2 * Real.pi) ^ 2) ^ 2 * (1 + ‖q‖) ^ 2 * (1 + ‖ξ‖) ^ 4 := by ring)
  have hB2 := integrable_fourier_bilin hf hu
    (φ := fun q ξ => ((gMinus θ (ξ + q) * gMinus θ ξ : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp
      (((continuous_gMinus θ).comp (continuous_snd.add continuous_fst)).mul
        ((continuous_gMinus θ).comp continuous_snd)))
    (C := (1 + |θ|) ^ 2) (m := 0) (k := 0) (fun q ξ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (gMinus_nonneg θ _) (gMinus_nonneg θ _))]
      simp only [pow_zero, mul_one]
      have h1 := gMinus_le θ (ξ + q)
      have h2 := gMinus_le θ ξ
      have := mul_le_mul h1 h2 (gMinus_nonneg _ _) (by positivity)
      linarith)
  have hB3_i : ∀ i : Fin d,
      (∀ q, Integrable (fun ξ => K q ξ * (((2 * Real.pi) ^ 2 * (ξ + q) i * ξ i : ℝ) : ℂ))) ∧
      Integrable (fun q => 𝓕 fc q * ∫ ξ, K q ξ * (((2 * Real.pi) ^ 2 * (ξ + q) i * ξ i : ℝ) : ℂ)) := by
    intro i
    refine integrable_fourier_bilin hf hu
      (φ := fun q ξ => (((2 * Real.pi) ^ 2 * (ξ + q) i * ξ i : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        ((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
            (continuous_snd.add continuous_fst))).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_snd)))
      (C := (2 * Real.pi) ^ 2) (m := 1) (k := 2) (fun q ξ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : |(ξ + q) i| ≤ ‖ξ + q‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ + q) i
    have h2 : |ξ i| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
    have h3 : ‖ξ + q‖ ≤ (1 + ‖q‖) * (1 + ‖ξ‖) := by
      have := norm_add_le ξ q; have := norm_nonneg ξ; have := norm_nonneg q; nlinarith
    have h4 : ‖ξ‖ ≤ 1 + ‖ξ‖ := by linarith
    have h5 : |(ξ + q) i| * |ξ i| ≤ (1 + ‖q‖) * (1 + ‖ξ‖) ^ 2 := by
      calc |(ξ + q) i| * |ξ i|
          ≤ ‖ξ + q‖ * ‖ξ‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
        _ ≤ ((1 + ‖q‖) * (1 + ‖ξ‖)) * (1 + ‖ξ‖) :=
            mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
        _ = (1 + ‖q‖) * (1 + ‖ξ‖) ^ 2 := by ring
    simp only [pow_one]
    calc (2 * Real.pi) ^ 2 * |(ξ + q) i| * |ξ i|
        = (2 * Real.pi) ^ 2 * (|(ξ + q) i| * |ξ i|) := by ring
      _ ≤ (2 * Real.pi) ^ 2 * ((1 + ‖q‖) * (1 + ‖ξ‖) ^ 2) :=
          mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      _ = (2 * Real.pi) ^ 2 * (1 + ‖q‖) * (1 + ‖ξ‖) ^ 2 := by ring
  have hB4 := integrable_fourier_bilin hf hu
    (φ := fun _ _ => (1 : ℂ)) continuous_const
    (C := 1) (m := 0) (k := 0) (fun q ξ => by simp)
  have hB5_i : ∀ i : Fin d,
      (∀ q, Integrable (fun ξ => K q ξ * ((1 / 2 * (2 * Real.pi * q i) ^ 2 : ℝ) : ℂ))) ∧
      Integrable (fun q => 𝓕 fc q * ∫ ξ, K q ξ * ((1 / 2 * (2 * Real.pi * q i) ^ 2 : ℝ) : ℂ)) := by
    intro i
    refine integrable_fourier_bilin hf hu
      (φ := fun q _ => ((1 / 2 * (2 * Real.pi * q i) ^ 2 : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_const.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_fst)).pow 2)))
      (C := 1 / 2 * (2 * Real.pi) ^ 2) (m := 2) (k := 0) (fun q ξ => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [pow_zero, mul_one]
    have h1 : |q i| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q i
    have h2 : (q i) ^ 2 ≤ (1 + ‖q‖) ^ 2 := by
      have hn : 0 ≤ ‖q‖ := norm_nonneg q
      have hsq : (q i) ^ 2 = |q i| ^ 2 := (sq_abs _).symm
      rw [hsq]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have : 1 / 2 * (2 * Real.pi * q i) ^ 2 = (1 / 2 * (2 * Real.pi) ^ 2) * (q i) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  -- Step 5: Combine the sums over `i` for grad and ibp
  have hT3_grad : (∑ i : Fin d, ∫ x, fc x * ((‖pd i u x‖ ^ 2 : ℝ) : ℂ))
      = ∫ q, 𝓕 fc q * ∫ ξ, K q ξ * (((2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ : ℝ) : ℂ) := by
    simp_rw [hT3_grad_i]
    rw [← integral_finset_sum _ (fun i _ => (hB3_i i).2)]
    congr 1; ext q
    rw [← Finset.mul_sum, ← integral_finset_sum _ (fun i _ => (hB3_i i).1 q)]
    congr 1; congr 1; ext ξ
    rw [← Finset.mul_sum, inner_eq_sum]
    simp only [← Complex.ofReal_sum, Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hT3_ibp : ((1 / 2 : ℂ) * ∑ i : Fin d, ∫ x, ((pd i f x : ℝ) : ℂ) * ((pd i (fun y => ‖u y‖ ^ 2) x : ℝ) : ℂ))
      = ∫ q, 𝓕 fc q * ∫ ξ, K q ξ * ((1 / 2 * kin q : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    simp_rw [hT3_ibp_i]
    rw [← integral_finset_sum _ (fun i _ => (hB5_i i).2)]
    congr 1; ext q
    rw [← Finset.mul_sum, ← integral_finset_sum _ (fun i _ => (hB5_i i).1 q)]
    congr 1; congr 1; ext ξ
    rw [← Finset.mul_sum]
    simp only [← Complex.ofReal_sum]
    congr 1; congr 1
    unfold kin
    rw [mul_pow, norm_sq_eq_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hB3_all : (∀ q, Integrable (fun ξ => K q ξ * (((2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ : ℝ) : ℂ))) ∧
      Integrable (fun q => 𝓕 fc q * ∫ ξ, K q ξ * (((2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ : ℝ) : ℂ)) := by
    constructor
    · intro q
      have h := integrable_finset_sum (Finset.univ : Finset (Fin d)) (fun i _ => (hB3_i i).1 q)
      refine h.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [← Finset.mul_sum, inner_eq_sum]
      simp only [← Complex.ofReal_sum, Finset.mul_sum]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · have h := integrable_finset_sum (Finset.univ : Finset (Fin d)) (fun i _ => (hB3_i i).2)
      refine h.congr (Eventually.of_forall fun q => ?_)
      dsimp only
      rw [← Finset.mul_sum, ← integral_finset_sum _ (fun i _ => (hB3_i i).1 q)]
      congr 1; congr 1; ext ξ
      rw [← Finset.mul_sum, inner_eq_sum]
      simp only [← Complex.ofReal_sum, Finset.mul_sum]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  have hB5_all : (∀ q, Integrable (fun ξ => K q ξ * ((1 / 2 * kin q : ℝ) : ℂ))) ∧
      Integrable (fun q => 𝓕 fc q * ∫ ξ, K q ξ * ((1 / 2 * kin q : ℝ) : ℂ)) := by
    constructor
    · intro q
      have h := integrable_finset_sum (Finset.univ : Finset (Fin d)) (fun i _ => (hB5_i i).1 q)
      refine h.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [← Finset.mul_sum]
      simp only [← Complex.ofReal_sum]
      congr 1; congr 1
      unfold kin
      rw [mul_pow, norm_sq_eq_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · have h := integrable_finset_sum (Finset.univ : Finset (Fin d)) (fun i _ => (hB5_i i).2)
      refine h.congr (Eventually.of_forall fun q => ?_)
      dsimp only
      rw [← Finset.mul_sum, ← integral_finset_sum _ (fun i _ => (hB5_i i).1 q)]
      congr 1; congr 1; ext ξ
      rw [← Finset.mul_sum]
      simp only [← Complex.ofReal_sum]
      congr 1; congr 1
      unfold kin
      rw [mul_pow, norm_sq_eq_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  -- Step 6: Merge all 5 momentum-space integrals and simplify the algebraic kernel
  have h12_q : Integrable (fun q =>
      (𝓕 fc q * ∫ ξ, K q ξ * ((gPlus θ (ξ + q) * gPlus θ ξ : ℝ) : ℂ))
        - (𝓕 fc q * ∫ ξ, K q ξ * ((gMinus θ (ξ + q) * gMinus θ ξ : ℝ) : ℂ))) :=
    hB1.2.sub hB2.2
  have h4θ_q : Integrable (fun q => (θ : ℂ) * (𝓕 fc q * ∫ ξ, K q ξ * (1 : ℂ))) :=
    hB4.2.const_mul (θ : ℂ)
  have h34_q : Integrable (fun q =>
      (𝓕 fc q * ∫ ξ, K q ξ * (((2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ : ℝ) : ℂ))
        - (θ : ℂ) * (𝓕 fc q * ∫ ξ, K q ξ * (1 : ℂ))) :=
    hB3_all.2.sub h4θ_q
  have h345_q : Integrable (fun q =>
      ((𝓕 fc q * ∫ ξ, K q ξ * (((2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ : ℝ) : ℂ))
        - (θ : ℂ) * (𝓕 fc q * ∫ ξ, K q ξ * (1 : ℂ)))
      + (𝓕 fc q * ∫ ξ, K q ξ * ((1 / 2 * kin q : ℝ) : ℂ))) :=
    h34_q.add hB5_all.2
  rw [Complex.ofReal_sub, Complex.ofReal_sub, hT1, hT2, hT3_split, hT3_grad, hT3_mass, hT3_ibp]
  rw [← integral_sub hB1.2 hB2.2,
    ← integral_const_mul (θ : ℂ),
    ← integral_sub hB3_all.2 h4θ_q,
    ← integral_add h34_q hB5_all.2,
    ← integral_sub h12_q h345_q,
    ← integral_const_mul]
  congr 1; ext q
  have h12_ξ : Integrable (fun ξ =>
      K q ξ * ((gPlus θ (ξ + q) * gPlus θ ξ : ℝ) : ℂ)
        - K q ξ * ((gMinus θ (ξ + q) * gMinus θ ξ : ℝ) : ℂ)) :=
    (hB1.1 q).sub (hB2.1 q)
  have h4θ_ξ : Integrable (fun ξ => (θ : ℂ) * (K q ξ * (1 : ℂ))) :=
    (hB4.1 q).const_mul (θ : ℂ)
  have h34_ξ : Integrable (fun ξ =>
      K q ξ * (((2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ : ℝ) : ℂ)
        - (θ : ℂ) * (K q ξ * (1 : ℂ))) :=
    (hB3_all.1 q).sub h4θ_ξ
  have h345_ξ : Integrable (fun ξ =>
      (K q ξ * (((2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ : ℝ) : ℂ)
        - (θ : ℂ) * (K q ξ * (1 : ℂ)))
      + K q ξ * ((1 / 2 * kin q : ℝ) : ℂ)) :=
    h34_ξ.add (hB5_all.1 q)
  have hmerge_q :
      (𝓕 fc q * ∫ ξ, K q ξ * ((gPlus θ (ξ + q) * gPlus θ ξ : ℝ) : ℂ))
        - (𝓕 fc q * ∫ ξ, K q ξ * ((gMinus θ (ξ + q) * gMinus θ ξ : ℝ) : ℂ))
        - (((𝓕 fc q * ∫ ξ, K q ξ * (((2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ : ℝ) : ℂ))
            - (θ : ℂ) * (𝓕 fc q * ∫ ξ, K q ξ * (1 : ℂ)))
          + (𝓕 fc q * ∫ ξ, K q ξ * ((1 / 2 * kin q : ℝ) : ℂ)))
      = 𝓕 fc q * ((∫ ξ, K q ξ * ((gPlus θ (ξ + q) * gPlus θ ξ : ℝ) : ℂ))
        - (∫ ξ, K q ξ * ((gMinus θ (ξ + q) * gMinus θ ξ : ℝ) : ℂ))
        - (((∫ ξ, K q ξ * (((2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ : ℝ) : ℂ))
            - (θ : ℂ) * (∫ ξ, K q ξ * (1 : ℂ)))
          + (∫ ξ, K q ξ * ((1 / 2 * kin q : ℝ) : ℂ)))) := by ring
  rw [hmerge_q, ← integral_sub (hB1.1 q) (hB2.1 q), ← integral_const_mul (θ : ℂ),
    ← integral_sub (hB3_all.1 q) h4θ_ξ,
    ← integral_add h34_ξ (hB5_all.1 q),
    ← integral_sub h12_ξ h345_ξ,
    show -(1 / 2 : ℂ) * (𝓕 fc q * ∫ ξ, K q ξ *
        (((gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 - (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 : ℝ) : ℂ))
      = 𝓕 fc q * (-(1 / 2 : ℂ) * ∫ ξ, K q ξ *
        (((gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 - (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 : ℝ) : ℂ)) by ring]
  congr 1
  rw [← integral_const_mul]
  congr 1; ext ξ
  have halg : (gPlus θ (ξ + q) * gPlus θ ξ - gMinus θ (ξ + q) * gMinus θ ξ)
      - (((2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ - θ) + 1 / 2 * kin q)
      = -(1 / 2) * ((gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 - (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2) := by
    have hinner_id : (2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ + 1 / 2 * kin q
        = 1 / 2 * (kin (ξ + q) + kin ξ) := by
      unfold kin
      have h1 : 2 * inner ℝ (ξ + q) ξ + ‖q‖ ^ 2 = ‖ξ + q‖ ^ 2 + ‖ξ‖ ^ 2 := by
        rw [inner_add_left, real_inner_self_eq_norm_sq, norm_add_sq_real, real_inner_comm q ξ]
        ring
      linear_combination 1 / 2 * (2 * Real.pi) ^ 2 * h1
    have hgp1 := gPlus_sq_sub_gMinus_sq θ (ξ + q)
    have hgp2 := gPlus_sq_sub_gMinus_sq θ ξ
    linear_combination -hinner_id + 1 / 2 * hgp1 + 1 / 2 * hgp2
  have halgC : (((gPlus θ (ξ + q) * gPlus θ ξ : ℝ) : ℂ) - ((gMinus θ (ξ + q) * gMinus θ ξ : ℝ) : ℂ))
      - (((((2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ : ℝ) : ℂ) - (θ : ℂ)) + ((1 / 2 * kin q : ℝ) : ℂ))
      = -(1 / 2 : ℂ) * (((gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 - (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 : ℝ) : ℂ) := by
    have hcast := congrArg (fun r : ℝ => (r : ℂ)) halg
    simpa [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hcast
  calc K q ξ * ((gPlus θ (ξ + q) * gPlus θ ξ : ℝ) : ℂ)
        - K q ξ * ((gMinus θ (ξ + q) * gMinus θ ξ : ℝ) : ℂ)
        - (K q ξ * (((2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ : ℝ) : ℂ)
            - (θ : ℂ) * (K q ξ * 1) + K q ξ * ((1 / 2 * kin q : ℝ) : ℂ))
      = K q ξ * ((((gPlus θ (ξ + q) * gPlus θ ξ : ℝ) : ℂ) - ((gMinus θ (ξ + q) * gMinus θ ξ : ℝ) : ℂ))
          - (((((2 * Real.pi) ^ 2 * inner ℝ (ξ + q) ξ : ℝ) : ℂ) - (θ : ℂ))
            + ((1 / 2 * kin q : ℝ) : ℂ))) := by ring
    _ = K q ξ * (-(1 / 2 : ℂ) *
          (((gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 - (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 : ℝ) : ℂ)) := by
        rw [halgC]
    _ = -(1 / 2 : ℂ) * (K q ξ *
          (((gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 - (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 : ℝ) : ℂ)) := by
        ring

private lemma sea_term_pointwise {f : E d → ℝ}
    (hf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d))) (θ : ℝ) (y : E d) :
    |(∫ x, f x * ‖𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ)) (x - y)‖ ^ 2) - seaEnergy d θ * f y|
      ≤ 1 / 2 * ∫ q, ‖𝓕 (fun x => (f x : ℂ)) q‖ * ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 := by
  let g : E d → ℝ := gMinus θ
  let gc : E d → ℂ := fun ξ => (g ξ : ℂ)
  let fc : E d → ℂ := fun x => (f x : ℂ)
  have hg_cont : Continuous g := continuous_gMinus θ
  have hg_supp : HasCompactSupport g := hasCompactSupport_gMinus θ
  have hg_sq_int : Integrable (fun ξ : E d => g ξ ^ 2) :=
    (hg_cont.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hg_supp)
  have hsea_eq : seaEnergy d θ = ∫ ξ : E d, g ξ ^ 2 := by
    unfold seaEnergy; congr 1; ext ξ; exact (gMinus_sq θ ξ).symm
  let hy : E d → ℂ := fun ξ => (Real.fourierChar (-inner ℝ ξ y) : ℂ) * gc ξ
  have hhy_cont : Continuous hy :=
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)).mul
      (Complex.continuous_ofReal.comp hg_cont)
  have hhy_supp : HasCompactSupport hy := (hasCompactSupport_ofReal hg_supp).mul_left
  have hhy_int : Integrable hy := hhy_cont.integrable_of_hasCompactSupport hhy_supp
  have hhy_l2 : MemLp hy 2 := by
    rw [memLp_two_iff_integrable_sq_norm hhy_cont.aestronglyMeasurable]
    exact (hhy_cont.norm.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_norm_sq hhy_supp)
  have hshift : ∀ x, 𝓕⁻ gc (x - y) = 𝓕⁻ hy x := by
    intro x
    rw [fourierInv_apply, fourierInv_apply]
    congr 1; ext ξ
    rw [inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
    simp only [hy]
    ring
  have h1 : ((∫ x, f x * ‖𝓕⁻ gc (x - y)‖ ^ 2 : ℝ) : ℂ)
      = ∫ q, 𝓕 fc q * (Real.fourierChar (inner ℝ q y) : ℂ) * ((∫ ξ : E d, g (ξ + q) * g ξ : ℝ) : ℂ) := by
    rw [complex_ofReal_integral]
    have h := integral_mul_norm_sq hf hhy_int hhy_l2
    have heq : (∫ x, ((f x * ‖𝓕⁻ gc (x - y)‖ ^ 2 : ℝ) : ℂ))
        = ∫ x, fc x * ((‖𝓕⁻ hy x‖ ^ 2 : ℝ) : ℂ) := by
      congr 1; ext x; rw [hshift x]; simp [fc]
    rw [heq, h]
    congr 1; ext q
    rw [complex_ofReal_integral, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    congr 1; ext ξ
    simp only [hy, gc, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [conj_circle_coe, ← AddChar.map_neg_eq_inv, neg_neg]
    have hchar : ((Real.fourierChar (inner ℝ (ξ + q) y) : ℂ) *
        (Real.fourierChar (-inner ℝ ξ y) : ℂ)) = (Real.fourierChar (inner ℝ q y) : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_left]
      congr 2
      ring
    calc (Real.fourierChar (inner ℝ (ξ + q) y) : ℂ) * (g (ξ + q) : ℂ) *
          ((Real.fourierChar (-inner ℝ ξ y) : ℂ) * (g ξ : ℂ))
        = ((Real.fourierChar (inner ℝ (ξ + q) y) : ℂ) * (Real.fourierChar (-inner ℝ ξ y) : ℂ)) *
            ((g (ξ + q) : ℂ) * (g ξ : ℂ)) := by ring
      _ = (Real.fourierChar (inner ℝ q y) : ℂ) * ((g (ξ + q) : ℂ) * (g ξ : ℂ)) := by
          rw [hchar]
  have h2 : ((seaEnergy d θ * f y : ℝ) : ℂ)
      = ∫ q, 𝓕 fc q * (Real.fourierChar (inner ℝ q y) : ℂ) * ((seaEnergy d θ : ℝ) : ℂ) := by
    have hinv_f : fc y = ∫ q, (Real.fourierChar (inner ℝ q y) : ℂ) * 𝓕 fc q :=
      (congr_fun (fourierInv_fourier_test hf) y).symm.trans (fourierInv_apply (𝓕 fc) y)
    rw [Complex.ofReal_mul]
    change ((seaEnergy d θ : ℝ) : ℂ) * fc y = _
    rw [hinv_f, ← integral_const_mul]
    congr 1; ext q; ring
  have hint1 : Integrable (fun q =>
      𝓕 fc q * (Real.fourierChar (inner ℝ q y) : ℂ) * ((∫ ξ : E d, g (ξ + q) * g ξ : ℝ) : ℂ)) := by
    have hjoint : Continuous (Function.uncurry fun q ξ : E d => g (ξ + q) * g ξ) :=
      (hg_cont.comp (continuous_snd.add continuous_fst)).mul (hg_cont.comp continuous_snd)
    have hmeas : AEStronglyMeasurable (fun q => ((∫ ξ : E d, g (ξ + q) * g ξ : ℝ) : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        hjoint.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    have hfc_int := integrable_fourier_of_test hf
    have hdom : Integrable (fun q => (∫ ξ : E d, g ξ ^ 2) * ‖𝓕 fc q‖) := hfc_int.norm.const_mul _
    have hchar_cont : Continuous (fun q : E d => (Real.fourierChar (inner ℝ q y) : ℂ)) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)))
    refine hdom.mono'
      (((continuous_fourier (integrable_of_test hf)).mul hchar_cont).aestronglyMeasurable.mul hmeas)
      (Eventually.of_forall fun q => ?_)
    rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    have hnn : 0 ≤ ∫ ξ : E d, g (ξ + q) * g ξ :=
      integral_nonneg fun ξ => mul_nonneg (gMinus_nonneg θ _) (gMinus_nonneg θ _)
    rw [Real.norm_of_nonneg hnn]
    have hprod_le : ∫ ξ : E d, g (ξ + q) * g ξ ≤ ∫ ξ : E d, g ξ ^ 2 := by
      have hgi : Integrable (fun ξ : E d => g (ξ + q) * g ξ) :=
        ((hg_cont.comp (continuous_id.add continuous_const)).mul hg_cont).integrable_of_hasCompactSupport
          hg_supp.mul_left
      calc ∫ ξ : E d, g (ξ + q) * g ξ
          ≤ ∫ ξ : E d, (1 / 2 * g (ξ + q) ^ 2 + 1 / 2 * g ξ ^ 2) :=
            integral_mono hgi (((hg_sq_int.comp_add_right q).const_mul (1 / 2)).add
              (hg_sq_int.const_mul (1 / 2))) fun ξ => by nlinarith [sq_nonneg (g (ξ + q) - g ξ)]
        _ = 1 / 2 * (∫ ξ : E d, g (ξ + q) ^ 2) + 1 / 2 * (∫ ξ : E d, g ξ ^ 2) := by
            rw [integral_add ((hg_sq_int.comp_add_right q).const_mul _) (hg_sq_int.const_mul _),
              integral_const_mul, integral_const_mul]
        _ = ∫ ξ : E d, g ξ ^ 2 := by
            rw [integral_add_right_eq_self (fun ξ => g ξ ^ 2) q]; ring
    calc ‖𝓕 fc q‖ * ∫ ξ : E d, g (ξ + q) * g ξ
        ≤ ‖𝓕 fc q‖ * ∫ ξ : E d, g ξ ^ 2 := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ = (∫ ξ : E d, g ξ ^ 2) * ‖𝓕 fc q‖ := mul_comm _ _
  have hint2 : Integrable (fun q =>
      𝓕 fc q * (Real.fourierChar (inner ℝ q y) : ℂ) * ((seaEnergy d θ : ℝ) : ℂ)) := by
    have hfc_int := integrable_fourier_of_test hf
    have hchar_cont : Continuous (fun q : E d => (Real.fourierChar (inner ℝ q y) : ℂ)) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)))
    refine (hfc_int.norm.const_mul |seaEnergy d θ|).mono'
      ((((continuous_fourier (integrable_of_test hf)).mul hchar_cont).mul continuous_const).aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  have hdiff_id : ∀ q,
      (∫ ξ : E d, g (ξ + q) * g ξ) - seaEnergy d θ
        = -(1 / 2) * ∫ ξ : E d, (g (ξ + q) - g ξ) ^ 2 := by
    intro q
    have hgi : Integrable (fun ξ : E d => g (ξ + q) * g ξ) :=
      ((hg_cont.comp (continuous_id.add continuous_const)).mul hg_cont).integrable_of_hasCompactSupport
        hg_supp.mul_left
    have hsym_int : Integrable (fun ξ : E d => 1 / 2 * g (ξ + q) ^ 2 + 1 / 2 * g ξ ^ 2) :=
      ((hg_sq_int.comp_add_right q).const_mul (1 / 2)).add (hg_sq_int.const_mul (1 / 2))
    have hsea_sym : seaEnergy d θ = ∫ ξ : E d, (1 / 2 * g (ξ + q) ^ 2 + 1 / 2 * g ξ ^ 2) := by
      rw [integral_add ((hg_sq_int.comp_add_right q).const_mul _) (hg_sq_int.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_add_right_eq_self (fun ξ => g ξ ^ 2) q, hsea_eq]
      ring
    rw [hsea_sym, ← integral_sub hgi hsym_int, ← integral_const_mul]
    congr 1; ext ξ; ring
  have hdiff_C : (((∫ x, f x * ‖𝓕⁻ gc (x - y)‖ ^ 2) - seaEnergy d θ * f y : ℝ) : ℂ)
      = ∫ q, 𝓕 fc q * (Real.fourierChar (inner ℝ q y) : ℂ) *
          ((-(1 / 2) * ∫ ξ : E d, (g (ξ + q) - g ξ) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, h1, h2, ← integral_sub hint1 hint2]
    congr 1; ext q
    rw [← mul_sub, ← Complex.ofReal_sub, hdiff_id q]
  have hnorm_eq : |(∫ x, f x * ‖𝓕⁻ gc (x - y)‖ ^ 2) - seaEnergy d θ * f y|
      = ‖(((∫ x, f x * ‖𝓕⁻ gc (x - y)‖ ^ 2) - seaEnergy d θ * f y : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hdiff_C]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← integral_const_mul]
  congr 1; ext q
  have hnn : 0 ≤ ∫ ξ : E d, (g (ξ + q) - g ξ) ^ 2 := integral_nonneg fun ξ => sq_nonneg _
  rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hnn]
  ring

/-- The term with `1_Ω`. -/
theorem sea_term {f : E d → ℝ} (hf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d))) {Ω : Set (E d)}
    (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) (hd : 1 ≤ d) (θ : ℝ) :
    |(∫ x, f x * ∫ y in Ω, ‖𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ)) (x - y)‖ ^ 2) - seaEnergy d θ * ∫ x in Ω, f x|
      ≤ 1 / 2 * volume.real Ω * ∫ q, ‖𝓕 (fun x => (f x : ℂ)) q‖ * ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 := by
  let gc : E d → ℂ := fun ξ => (gMinus θ ξ : ℂ)
  have hprod_int : Integrable (fun p : E d × E d => f p.1 * ‖𝓕⁻ gc (p.1 - p.2)‖ ^ 2)
      (volume.prod (volume.restrict Ω)) := integrable_sea_prod hf hvol θ
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvol⟩
  have hswap : (∫ x, f x * ∫ y in Ω, ‖𝓕⁻ gc (x - y)‖ ^ 2)
      = ∫ y in Ω, ∫ x, f x * ‖𝓕⁻ gc (x - y)‖ ^ 2 := by
    calc ∫ x, f x * ∫ y in Ω, ‖𝓕⁻ gc (x - y)‖ ^ 2
        = ∫ x, ∫ y in Ω, f x * ‖𝓕⁻ gc (x - y)‖ ^ 2 := by
          congr 1; ext x; rw [← integral_const_mul]
      _ = ∫ y in Ω, ∫ x, f x * ‖𝓕⁻ gc (x - y)‖ ^ 2 :=
          MeasureTheory.integral_integral_swap hprod_int
  have hsub_int : Integrable (fun y => (∫ x, f x * ‖𝓕⁻ gc (x - y)‖ ^ 2) - seaEnergy d θ * f y)
      (volume.restrict Ω) :=
    hprod_int.integral_prod_right.sub
      ((integrable_of_ofReal_test hf).integrableOn.const_mul (seaEnergy d θ))
  rw [hswap, ← integral_const_mul,
    ← integral_sub hprod_int.integral_prod_right
      ((integrable_of_ofReal_test hf).integrableOn.const_mul (seaEnergy d θ))]
  refine abs_integral_le_integral_abs.trans ?_
  have hmono : ∫ y in Ω, |(∫ x, f x * ‖𝓕⁻ gc (x - y)‖ ^ 2) - seaEnergy d θ * f y|
      ≤ ∫ y in Ω, (1 / 2 * ∫ q, ‖𝓕 (fun x => (f x : ℂ)) q‖ * ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2) :=
    integral_mono hsub_int.abs (integrable_const _) (fun y => sea_term_pointwise hf θ y)
  refine hmono.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]
  ring

private lemma integral_mul_locDens_eq {θ : ℝ} {Ω : Set (E d)} (hvol : volume Ω ≠ ⊤)
    {ι : Type} [Fintype ι] {G : ι → E d → ℂ} (hG : IsBessel Ω G)
    {f : E d → ℝ} (hf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d))) :
    (∫ x, f x * locDens θ Ω G x)
      = (∑ l, ∫ x, f x * ‖filt (gPlus θ) (G l) x‖ ^ 2)
        + ((∫ x, f x * ∫ y in Ω, ‖𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ)) (x - y)‖ ^ 2)
          - ∑ l, ∫ x, f x * ‖filt (gMinus θ) (G l) x‖ ^ 2) := by
  let gc : E d → ℂ := fun ξ => (gMinus θ ξ : ℂ)
  have hG_univ : ∀ l, G l ∈ testFunctions (univ : Set (E d)) := fun l =>
    ⟨(hG.mem l).1, (hG.mem l).2.1, subset_univ _⟩
  have hf_cont : Continuous f := (contDiff_of_ofReal_test hf).continuous
  have hf_supp : HasCompactSupport f := hasCompactSupport_of_ofReal_test hf
  obtain ⟨Bf, _, hBf⟩ := exists_bound_of_continuous_hasCompactSupport hf_cont hf_supp
  have hfilt_p_int : ∀ l, Integrable (fun x => f x * ‖filt (gPlus θ) (G l) x‖ ^ 2) := by
    intro l
    have hl := integrable_gPlus_mul_fourier (hG_univ l) θ
    have hw_cont : Continuous (filt (gPlus θ) (G l)) := continuous_fourierInv hl.1
    have hw_sq : Integrable (fun x => ‖filt (gPlus θ) (G l) x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm hw_cont.aestronglyMeasurable).mp (plancherel_inv hl.1 hl.2).1
    refine (hw_sq.const_mul Bf).mono' (hf_cont.mul (hw_cont.norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hBf x) (sq_nonneg _)
  have hfilt_m_int : ∀ l, Integrable (fun x => f x * ‖filt (gMinus θ) (G l) x‖ ^ 2) := by
    intro l
    have hl := integrable_gMinus_mul_fourier (hG_univ l) θ
    have hw_cont : Continuous (filt (gMinus θ) (G l)) := continuous_fourierInv hl.1
    have hw_sq : Integrable (fun x => ‖filt (gMinus θ) (G l) x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm hw_cont.aestronglyMeasurable).mp (plancherel_inv hl.1 hl.2).1
    refine (hw_sq.const_mul Bf).mono' (hf_cont.mul (hw_cont.norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hBf x) (sq_nonneg _)
  have hsea_x_int : Integrable (fun x => f x * ∫ y in Ω, ‖𝓕⁻ gc (x - y)‖ ^ 2) := by
    have h := (integrable_sea_prod hf hvol θ).integral_prod_left
    refine h.congr (Eventually.of_forall fun x => ?_)
    exact integral_const_mul (f x) _
  have hfun : (fun x => f x * locDens θ Ω G x)
      = (fun x => (∑ l, f x * ‖filt (gPlus θ) (G l) x‖ ^ 2)
        + ((f x * ∫ y in Ω, ‖𝓕⁻ gc (x - y)‖ ^ 2)
          - ∑ l, f x * ‖filt (gMinus θ) (G l) x‖ ^ 2)) := by
    ext x
    unfold locDens
    simp only [gc, mul_add, mul_sub, Finset.mul_sum]
  have hsum_p_int : Integrable (fun x => ∑ l, f x * ‖filt (gPlus θ) (G l) x‖ ^ 2) :=
    integrable_finset_sum _ fun l _ => hfilt_p_int l
  have hsum_m_int : Integrable (fun x => ∑ l, f x * ‖filt (gMinus θ) (G l) x‖ ^ 2) :=
    integrable_finset_sum _ fun l _ => hfilt_m_int l
  have hdiff_int : Integrable (fun x =>
      (f x * ∫ y in Ω, ‖𝓕⁻ gc (x - y)‖ ^ 2) - ∑ l, f x * ‖filt (gMinus θ) (G l) x‖ ^ 2) :=
    hsea_x_int.sub hsum_m_int
  rw [hfun, integral_add hsum_p_int hdiff_int, integral_sub hsea_x_int hsum_m_int,
    integral_finset_sum _ (fun l _ => hfilt_p_int l),
    integral_finset_sum _ (fun l _ => hfilt_m_int l)]

private lemma localEnergy_eq {θ : ℝ} {Ω : Set (E d)} (hΩ : MeasurableSet Ω)
    {ι : Type} [Fintype ι] {G : ι → E d → ℂ} (hG : IsBessel Ω G)
    {f : E d → ℝ} (hf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d))) :
    localEnergy θ Ω G f
      = (∑ l, ∫ x, (f x * (gradSq (G l) x - θ * ‖G l x‖ ^ 2)
          + 1 / 2 * ∑ i, pd i f x * pd i (fun y => ‖G l y‖ ^ 2) x))
        + seaEnergy d θ * ∫ x in Ω, f x := by
  have hG_univ : ∀ l, G l ∈ testFunctions (univ : Set (E d)) := fun l =>
    ⟨(hG.mem l).1, (hG.mem l).2.1, subset_univ _⟩
  have hf_cont : Continuous f := (contDiff_of_ofReal_test hf).continuous
  have hf_supp : HasCompactSupport f := hasCompactSupport_of_ofReal_test hf
  have hE_l_int : ∀ l, Integrable (fun x =>
      f x * (gradSq (G l) x - θ * ‖G l x‖ ^ 2)
        + 1 / 2 * ∑ i, pd i f x * pd i (fun y => ‖G l y‖ ^ 2) x) := by
    intro l
    have hgrad_cont : Continuous (gradSq (G l)) :=
      continuous_finsetSum _ fun i _ => ((pd_mem_testFunctions (hG_univ l) i).1.continuous.norm.pow 2)
    have h1 : Integrable (fun x => f x * (gradSq (G l) x - θ * ‖G l x‖ ^ 2)) :=
      (hf_cont.mul (hgrad_cont.sub (continuous_const.mul ((hG_univ l).1.continuous.norm.pow 2)))).integrable_of_hasCompactSupport
        hf_supp.mul_right
    have h2 : ∀ i : Fin d, Integrable (fun x => pd i f x * pd i (fun y => ‖G l y‖ ^ 2) x) := fun i =>
      ((contDiff_of_ofReal_test (pd_ofReal_mem_testFunctions hf i)).continuous.mul
        (contDiff_of_ofReal_test (pd_ofReal_mem_testFunctions (norm_sq_ofReal_mem_testFunctions (hG_univ l)) i)).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_of_ofReal_test (pd_ofReal_mem_testFunctions hf i)).mul_right
    exact h1.add ((integrable_finset_sum _ fun i _ => h2 i).const_mul (1 / 2))
  have hsea_ind_int : Integrable (fun x => seaEnergy d θ * Ω.indicator f x) :=
    ((integrable_indicator_iff hΩ).mpr (integrable_of_ofReal_test hf).integrableOn).const_mul _
  unfold localEnergy
  have hfun : (fun x => f x * (kinDens G x - θ * dens G x + seaEnergy d θ * Ω.indicator 1 x)
      + 1 / 2 * ∑ i, pd i f x * pd i (dens G) x)
      = (fun x => (∑ l, (f x * (gradSq (G l) x - θ * ‖G l x‖ ^ 2)
          + 1 / 2 * ∑ i, pd i f x * pd i (fun y => ‖G l y‖ ^ 2) x))
        + seaEnergy d θ * Ω.indicator f x) := by
    ext x
    have hpd_dens : ∀ i, pd i (dens G) x = ∑ l, pd i (fun y => ‖G l y‖ ^ 2) x := fun i =>
      pd_sum (fun l => (contDiff_of_ofReal_test (norm_sq_ofReal_mem_testFunctions (hG_univ l))).differentiable (by simp)) i x
    have hind : f x * (seaEnergy d θ * Ω.indicator (1 : E d → ℝ) x)
        = seaEnergy d θ * Ω.indicator f x := by
      by_cases hx : x ∈ Ω <;> simp [Set.indicator, hx, mul_comm]
    have hsum_ibp : (∑ i : Fin d, pd i f x * pd i (dens G) x)
        = ∑ l, ∑ i : Fin d, pd i f x * pd i (fun y => ‖G l y‖ ^ 2) x := by
      simp_rw [hpd_dens, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum_ibp]
    unfold kinDens dens
    have h1 : f x * (∑ l, gradSq (G l) x - θ * ∑ l, ‖G l x‖ ^ 2 + seaEnergy d θ * Ω.indicator 1 x)
        = (∑ l, f x * (gradSq (G l) x - θ * ‖G l x‖ ^ 2)) + seaEnergy d θ * Ω.indicator f x := by
      rw [mul_add, hind, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : (1 / 2 : ℝ) * ∑ l, ∑ i : Fin d, pd i f x * pd i (fun y => ‖G l y‖ ^ 2) x
        = ∑ l, 1 / 2 * ∑ i : Fin d, pd i f x * pd i (fun y => ‖G l y‖ ^ 2) x :=
      Finset.mul_sum _ _ _
    rw [h1, h2, Finset.sum_add_distrib]
    ring
  have hE_sum_int : Integrable (fun x => ∑ l, (f x * (gradSq (G l) x - θ * ‖G l x‖ ^ 2)
      + 1 / 2 * ∑ i, pd i f x * pd i (fun y => ‖G l y‖ ^ 2) x)) :=
    integrable_finset_sum _ fun l _ => hE_l_int l
  rw [hfun, integral_add hE_sum_int hsea_ind_int,
    integral_finset_sum _ (fun l _ => hE_l_int l), integral_const_mul, integral_indicator hΩ]

private lemma sub_sq_le_two_sq_add (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma norm_commutator_kernel_le (θ : ℝ) (q ξ : E d) :
    ‖(((gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 - (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 : ℝ) : ℂ)‖ ≤
      (4 * (1 + |θ| + (2 * Real.pi) ^ 2) ^ 2 + 4 * (1 + |θ|) ^ 2) * (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : |(gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 - (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2|
      ≤ (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 + (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 := by
    have hp : 0 ≤ (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 := sq_nonneg _
    have hm : 0 ≤ (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 := sq_nonneg _
    rw [abs_le]; constructor <;> linarith only [hp, hm]
  have htri : (1 + ‖ξ + q‖) ^ 2 ≤ (1 + ‖q‖) ^ 2 * (1 + ‖ξ‖) ^ 2 := by
    have ht : 1 + ‖ξ + q‖ ≤ (1 + ‖q‖) * (1 + ‖ξ‖) := by
      nlinarith only [norm_add_le ξ q, norm_nonneg ξ, norm_nonneg q]
    calc (1 + ‖ξ + q‖) ^ 2 ≤ ((1 + ‖q‖) * (1 + ‖ξ‖)) ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
      _ = (1 + ‖q‖) ^ 2 * (1 + ‖ξ‖) ^ 2 := mul_pow _ _ 2
  set B := 1 + |θ| + (2 * Real.pi) ^ 2
  have hB : 0 ≤ B := by positivity
  have hq4 : 1 ≤ (1 + ‖q‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg q])
  have hx4 : 1 ≤ (1 + ‖ξ‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg ξ])
  have hqx4 : 1 ≤ (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4 := one_le_mul_of_one_le_of_one_le hq4 hx4
  have hgp_q : gPlus θ (ξ + q) ^ 2 ≤ B ^ 2 * (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4 := by
    have hg1 : gPlus θ (ξ + q) ≤ B * ((1 + ‖q‖) ^ 2 * (1 + ‖ξ‖) ^ 2) :=
      (gPlus_le θ (ξ + q)).trans (mul_le_mul_of_nonneg_left htri hB)
    calc gPlus θ (ξ + q) ^ 2
        ≤ (B * ((1 + ‖q‖) ^ 2 * (1 + ‖ξ‖) ^ 2)) ^ 2 := pow_le_pow_left₀ (gPlus_nonneg _ _) hg1 2
      _ = B ^ 2 * (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4 := by ring
  have hgp_0 : gPlus θ ξ ^ 2 ≤ B ^ 2 * (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4 := by
    calc gPlus θ ξ ^ 2
        ≤ (B * (1 + ‖ξ‖) ^ 2) ^ 2 := pow_le_pow_left₀ (gPlus_nonneg _ _) (gPlus_le θ ξ) 2
      _ = (B ^ 2 * 1) * (1 + ‖ξ‖) ^ 4 := by ring
      _ ≤ (B ^ 2 * (1 + ‖q‖) ^ 4) * (1 + ‖ξ‖) ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq4 (sq_nonneg B)) (by positivity)
  have hgm_q : gMinus θ (ξ + q) ^ 2 ≤ (1 + |θ|) ^ 2 * (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4 := by
    have hsq : gMinus θ (ξ + q) ^ 2 ≤ (1 + |θ|) ^ 2 :=
      pow_le_pow_left₀ (gMinus_nonneg _ _) (gMinus_le θ (ξ + q)) 2
    calc gMinus θ (ξ + q) ^ 2
        ≤ (1 + |θ|) ^ 2 * 1 := by rw [mul_one]; exact hsq
      _ ≤ (1 + |θ|) ^ 2 * ((1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4) :=
          mul_le_mul_of_nonneg_left hqx4 (sq_nonneg _)
      _ = (1 + |θ|) ^ 2 * (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4 := by ring
  have hgm_0 : gMinus θ ξ ^ 2 ≤ (1 + |θ|) ^ 2 * (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4 := by
    have hsq : gMinus θ ξ ^ 2 ≤ (1 + |θ|) ^ 2 :=
      pow_le_pow_left₀ (gMinus_nonneg _ _) (gMinus_le θ ξ) 2
    calc gMinus θ ξ ^ 2
        ≤ (1 + |θ|) ^ 2 * 1 := by rw [mul_one]; exact hsq
      _ ≤ (1 + |θ|) ^ 2 * ((1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4) :=
          mul_le_mul_of_nonneg_left hqx4 (sq_nonneg _)
      _ = (1 + |θ|) ^ 2 * (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4 := by ring
  calc |(gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 - (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2|
      ≤ (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 + (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 := h1
    _ ≤ (2 * gPlus θ (ξ + q) ^ 2 + 2 * gPlus θ ξ ^ 2)
        + (2 * gMinus θ (ξ + q) ^ 2 + 2 * gMinus θ ξ ^ 2) :=
        add_le_add (sub_sq_le_two_sq_add _ _) (sub_sq_le_two_sq_add _ _)
    _ ≤ (2 * (B ^ 2 * (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4) + 2 * (B ^ 2 * (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4))
        + (2 * ((1 + |θ|) ^ 2 * (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4)
          + 2 * ((1 + |θ|) ^ 2 * (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4)) := by
        refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left hgp_q (by norm_num)
        · exact mul_le_mul_of_nonneg_left hgp_0 (by norm_num)
        · exact mul_le_mul_of_nonneg_left hgm_q (by norm_num)
        · exact mul_le_mul_of_nonneg_left hgm_0 (by norm_num)
    _ = (4 * B ^ 2 + 4 * (1 + |θ|) ^ 2) * (1 + ‖q‖) ^ 4 * (1 + ‖ξ‖) ^ 4 := by ring

private lemma local_error_G_bound {θ : ℝ} {Ω : Set (E d)} (hΩ : MeasurableSet Ω)
    (hvol : volume Ω ≠ ⊤) {ι : Type} [Fintype ι] {G : ι → E d → ℂ} (hG : IsBessel Ω G)
    {f : E d → ℝ} (hf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d)))
    {C₁ C₂ : ℝ}
    (hgm : ∀ q : E d, Integrable (fun ξ : E d => (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2) ∧
      ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 ≤ C₁ * qWeight q)
    (hgp : ∀ q : E d, ∀ (M : E d → ℝ) (A : ℝ),
      (∀ ξ, 0 ≤ M ξ) → (∀ ξ, M ξ ≤ A) → Integrable (fun ξ => (1 + kin ξ) * M ξ) →
      ∫ ξ, (1 + kin ξ) * M ξ ≤ A →
      Integrable (fun ξ : E d => (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M ξ) ∧
      ∫ ξ : E d, (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M ξ ≤ C₂ * A * qWeight q) :
    |∑ l, ((∫ x, f x * ‖filt (gPlus θ) (G l) x‖ ^ 2)
      - (∫ x, f x * ‖filt (gMinus θ) (G l) x‖ ^ 2)
      - ∫ x, (f x * (gradSq (G l) x - θ * ‖G l x‖ ^ 2)
          + 1 / 2 * ∑ i, pd i f x * pd i (fun y => ‖G l y‖ ^ 2) x))|
      ≤ (1 / 2 * (C₁ + C₂)) * size Ω G * ∫ q : E d, ‖𝓕 (fun x => (f x : ℂ)) q‖ * qWeight q := by
  let fc : E d → ℂ := fun x => (f x : ℂ)
  set A : ℝ := size Ω G
  set SG : ℝ := ∑ l, ((∫ x, f x * ‖filt (gPlus θ) (G l) x‖ ^ 2)
    - (∫ x, f x * ‖filt (gMinus θ) (G l) x‖ ^ 2)
    - ∫ x, (f x * (gradSq (G l) x - θ * ‖G l x‖ ^ 2)
        + 1 / 2 * ∑ i, pd i f x * pd i (fun y => ‖G l y‖ ^ 2) x))
  have hG_univ : ∀ l, G l ∈ testFunctions (univ : Set (E d)) := fun l =>
    ⟨(hG.mem l).1, (hG.mem l).2.1, subset_univ _⟩
  have hmass_nn : ∀ l, 0 ≤ mass (G l) := fun l => integral_nonneg fun x => sq_nonneg _
  have henergy_nn : ∀ l, 0 ≤ energy (G l) := fun l =>
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hvol_le_A : volume.real Ω ≤ A := by
    unfold A size
    have hsum_nn : 0 ≤ ∑ l, (mass (G l) + energy (G l)) :=
      Finset.sum_nonneg fun l _ => add_nonneg (hmass_nn l) (henergy_nn l)
    linarith
  have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg.trans hvol_le_A
  have hqW_int : Integrable (fun q : E d => ‖𝓕 fc q‖ * qWeight q) :=
    integrable_fourier_mul_qWeight hf
  let M : E d → ℝ := fun ξ => ∑ l, ‖𝓕 (G l) ξ‖ ^ 2
  have hM_nn : ∀ ξ, 0 ≤ M ξ := fun ξ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hM_le_A : ∀ ξ, M ξ ≤ A := fun ξ => (hG.momentum_le hΩ hvol ξ).trans hvol_le_A
  have hM_term_int : ∀ l, Integrable (fun ξ => ‖𝓕 (G l) ξ‖ ^ 2 + kin ξ * ‖𝓕 (G l) ξ‖ ^ 2) := fun l =>
    (mass_eq (hG_univ l)).1.add (energy_eq (hG_univ l)).1
  have hM_int : Integrable (fun ξ => (1 + kin ξ) * M ξ) := by
    have hfun : (fun ξ => (1 + kin ξ) * M ξ)
        = (fun ξ => ∑ l, (‖𝓕 (G l) ξ‖ ^ 2 + kin ξ * ‖𝓕 (G l) ξ‖ ^ 2)) := by
      ext ξ; simp only [M, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [hfun]
    exact integrable_finset_sum _ fun l _ => hM_term_int l
  have hM_int_le : ∫ ξ, (1 + kin ξ) * M ξ ≤ A := by
    have hfun : (fun ξ => (1 + kin ξ) * M ξ)
        = (fun ξ => ∑ l, (‖𝓕 (G l) ξ‖ ^ 2 + kin ξ * ‖𝓕 (G l) ξ‖ ^ 2)) := by
      ext ξ; simp only [M, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [hfun, integral_finset_sum _ fun l _ => hM_term_int l]
    have hsum_eq : (∑ l, ∫ ξ, (‖𝓕 (G l) ξ‖ ^ 2 + kin ξ * ‖𝓕 (G l) ξ‖ ^ 2))
        = ∑ l, (mass (G l) + energy (G l)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_add (mass_eq (hG_univ l)).1 (energy_eq (hG_univ l)).1,
        ← (mass_eq (hG_univ l)).2, ← (energy_eq (hG_univ l)).2]
    rw [hsum_eq]
    unfold A size
    have hvol_nn : 0 ≤ volume.real Ω := ENNReal.toReal_nonneg
    linarith
  let ψ : E d → E d → ℂ := fun q ξ =>
    (((gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 - (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 : ℝ) : ℂ)
  have hψ_cont : Continuous (Function.uncurry ψ) :=
    Complex.continuous_ofReal.comp
      ((((continuous_gPlus θ).comp (continuous_snd.add continuous_fst)).sub
        ((continuous_gPlus θ).comp continuous_snd)).pow 2 |>.sub
      ((((continuous_gMinus θ).comp (continuous_snd.add continuous_fst)).sub
        ((continuous_gMinus θ).comp continuous_snd)).pow 2))
  have hBl : ∀ l, (∀ q, Integrable (fun ξ => (starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ)) ∧
      Integrable (fun q => 𝓕 fc q * ∫ ξ, (starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ) :=
    fun l => integrable_fourier_bilin hf (hG_univ l) hψ_cont (norm_commutator_kernel_le θ)
  have hSG_C : (SG : ℂ) = -(1 / 2 : ℂ) * ∫ q, 𝓕 fc q *
      ∑ l, ∫ ξ, (starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ := by
    have hcomm : ∀ l, (((∫ x, f x * ‖filt (gPlus θ) (G l) x‖ ^ 2)
        - (∫ x, f x * ‖filt (gMinus θ) (G l) x‖ ^ 2)
        - ∫ x, (f x * (gradSq (G l) x - θ * ‖G l x‖ ^ 2)
            + 1 / 2 * ∑ i, pd i f x * pd i (fun y => ‖G l y‖ ^ 2) x) : ℝ) : ℂ)
        = -(1 / 2 : ℂ) * ∫ q, 𝓕 fc q * ∫ ξ, (starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ :=
      fun l => commutator_formula hf (hG_univ l) θ
    simp only [SG, Complex.ofReal_sum, hcomm]
    rw [← Finset.mul_sum, ← integral_finset_sum _ (fun l _ => (hBl l).2)]
    congr 1; congr 1; ext q
    rw [← Finset.mul_sum]
  have hnorm_SG : |SG| = ‖(SG : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [hnorm_SG, hSG_C, norm_mul, norm_neg, hhalf]
  have hq_int : Integrable (fun q => 𝓕 fc q *
      ∑ l, ∫ ξ, (starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ) := by
    have h := integrable_finset_sum (Finset.univ : Finset ι) (fun l _ => (hBl l).2)
    refine h.congr (Eventually.of_forall fun q => ?_)
    dsimp only
    exact (Finset.mul_sum _ _ _).symm
  have hstep1 : ‖∫ q, 𝓕 fc q * ∑ l, ∫ ξ, (starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ‖
      ≤ ∫ q, ((C₁ + C₂) * A) * (‖𝓕 fc q‖ * qWeight q) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono hq_int.norm (hqW_int.const_mul ((C₁ + C₂) * A)) fun q => ?_
    rw [norm_mul]
    have hsum_le : ‖∑ l, ∫ ξ, (starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ‖
        ≤ (C₁ + C₂) * A * qWeight q := by
      have h1 : ‖∑ l, ∫ ξ, (starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ‖
          ≤ ∑ l, ∫ ξ, ‖(starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => norm_integral_le_integral_norm _)
      have hnorm_l : ∀ l, Integrable (fun ξ =>
          ‖(starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ‖) :=
        fun l => ((hBl l).1 q).norm
      rw [← integral_finset_sum _ (fun l _ => hnorm_l l)] at h1
      have hgp_q := hgp q M A hM_nn hM_le_A hM_int hM_int_le
      have hgp_nq := hgp (-q) M A hM_nn hM_le_A hM_int hM_int_le
      have hgp_shift_int : Integrable (fun ξ : E d => (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M (ξ + q)) := by
        have h := hgp_nq.1.comp_add_right q
        refine h.congr (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [add_neg_cancel_right]
        ring
      have hgp_shift_le : ∫ ξ : E d, (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M (ξ + q)
          ≤ C₂ * A * qWeight q := by
        have heq : (∫ ξ : E d, (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M (ξ + q))
            = ∫ ξ : E d, (gPlus θ (ξ + -q) - gPlus θ ξ) ^ 2 * M ξ := by
          rw [← integral_add_right_eq_self (fun ξ : E d => (gPlus θ (ξ + -q) - gPlus θ ξ) ^ 2 * M ξ) q]
          congr 1; ext ξ
          rw [add_neg_cancel_right]
          ring
        rw [heq, ← qWeight_neg q]
        exact hgp_nq.2
      have hgm_q := hgm q
      have hM_cont : Continuous M :=
        continuous_finsetSum _ fun l _ => (continuous_fourier (integrable_of_test (hG_univ l))).norm.pow 2
      have hgm_M_int : Integrable (fun ξ : E d => (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * M ξ) := by
        refine (hgm_q.1.const_mul A).mono'
          ((((continuous_gMinus θ).comp (continuous_id.add continuous_const)).sub
            (continuous_gMinus θ)).pow 2 |>.mul hM_cont).aestronglyMeasurable
          (Eventually.of_forall fun ξ => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hM_nn ξ)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM_le_A ξ) (sq_nonneg _)
      have hgm_Mq_int : Integrable (fun ξ : E d => (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * M (ξ + q)) := by
        refine (hgm_q.1.const_mul A).mono'
          ((((continuous_gMinus θ).comp (continuous_id.add continuous_const)).sub
            (continuous_gMinus θ)).pow 2 |>.mul
            (hM_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable
          (Eventually.of_forall fun ξ => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hM_nn _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM_le_A _) (sq_nonneg _)
      have hgm_M_le : ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * M ξ ≤ C₁ * A * qWeight q := by
        calc ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * M ξ
            ≤ ∫ ξ : E d, A * (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 :=
              integral_mono hgm_M_int (hgm_q.1.const_mul A) fun ξ => by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hM_le_A ξ) (sq_nonneg _)
          _ = A * ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 := integral_const_mul _ _
          _ ≤ A * (C₁ * qWeight q) := mul_le_mul_of_nonneg_left hgm_q.2 hA_nn
          _ = C₁ * A * qWeight q := by ring
      have hgm_Mq_le : ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * M (ξ + q) ≤ C₁ * A * qWeight q := by
        calc ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * M (ξ + q)
            ≤ ∫ ξ : E d, A * (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 :=
              integral_mono hgm_Mq_int (hgm_q.1.const_mul A) fun ξ => by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hM_le_A _) (sq_nonneg _)
          _ = A * ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 := integral_const_mul _ _
          _ ≤ A * (C₁ * qWeight q) := mul_le_mul_of_nonneg_left hgm_q.2 hA_nn
          _ = C₁ * A * qWeight q := by ring
      have h12_int : Integrable (fun ξ : E d =>
          (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M (ξ + q)
            + (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M ξ) :=
        hgp_shift_int.add hgp_q.1
      have h123_int : Integrable (fun ξ : E d =>
          (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M (ξ + q)
            + (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M ξ
            + (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * M (ξ + q)) :=
        h12_int.add hgm_Mq_int
      have hdom_xi_int : Integrable (fun ξ : E d =>
          1 / 2 * ((gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M (ξ + q)
            + (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M ξ
            + (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * M (ξ + q)
            + (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * M ξ)) :=
        (h123_int.add hgm_M_int).const_mul (1 / 2)
      have h2 : (∫ ξ, ∑ l, ‖(starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ‖)
          ≤ ∫ ξ, 1 / 2 * ((gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M (ξ + q)
            + (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M ξ
            + (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * M (ξ + q)
            + (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * M ξ) := by
        refine integral_mono (integrable_finset_sum _ fun l _ => hnorm_l l) hdom_xi_int fun ξ => ?_
        have hψ_le : ‖ψ q ξ‖ ≤ (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 + (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have hp : 0 ≤ (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 := sq_nonneg _
          have hm : 0 ≤ (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 := sq_nonneg _
          rw [abs_le]; constructor <;> linarith
        have hcs : ∑ l, ‖𝓕 (G l) (ξ + q)‖ * ‖𝓕 (G l) ξ‖ ≤ 1 / 2 * (M (ξ + q) + M ξ) := by
          simp only [M, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun l _ => ?_
          nlinarith [sq_nonneg (‖𝓕 (G l) (ξ + q)‖ - ‖𝓕 (G l) ξ‖)]
        calc ∑ l, ‖(starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ‖
            = (∑ l, ‖𝓕 (G l) (ξ + q)‖ * ‖𝓕 (G l) ξ‖) * ‖ψ q ξ‖ := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun l _ => by rw [norm_mul, norm_mul, Complex.norm_conj]
          _ ≤ (1 / 2 * (M (ξ + q) + M ξ)) *
              ((gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 + (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2) :=
              mul_le_mul hcs hψ_le (norm_nonneg _)
                (mul_nonneg (by norm_num) (add_nonneg (hM_nn _) (hM_nn _)))
          _ = 1 / 2 * ((gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M (ξ + q)
              + (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M ξ
              + (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * M (ξ + q)
              + (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * M ξ) := by ring
      refine h1.trans (h2.trans ?_)
      rw [integral_const_mul,
        integral_add h123_int hgm_M_int,
        integral_add h12_int hgm_Mq_int,
        integral_add hgp_shift_int hgp_q.1]
      linarith [hgp_shift_le, hgp_q.2, hgm_Mq_le, hgm_M_le]
    calc ‖𝓕 fc q‖ * ‖∑ l, ∫ ξ, (starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ‖
        ≤ ‖𝓕 fc q‖ * ((C₁ + C₂) * A * qWeight q) := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ = (C₁ + C₂) * A * (‖𝓕 fc q‖ * qWeight q) := by ring
  calc 1 / 2 * ‖∫ q, 𝓕 fc q * ∑ l, ∫ ξ, (starRingEnd ℂ) (𝓕 (G l) (ξ + q)) * 𝓕 (G l) ξ * ψ q ξ‖
      ≤ 1 / 2 * ∫ q, ((C₁ + C₂) * A) * (‖𝓕 fc q‖ * qWeight q) :=
        mul_le_mul_of_nonneg_left hstep1 (by norm_num)
    _ = 1 / 2 * (((C₁ + C₂) * A) * ∫ q, ‖𝓕 fc q‖ * qWeight q) := by rw [integral_const_mul]
    _ = (1 / 2 * (C₁ + C₂)) * A * ∫ q, ‖𝓕 fc q‖ * qWeight q := by ring

theorem local_error (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ Ω : Set (E d), MeasurableSet Ω →
    volume Ω ≠ ⊤ → ∀ (ι : Type) [Fintype ι] (G : ι → E d → ℂ), IsBessel Ω G → ∀ f : E d → ℝ,
    (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d)) →
    |(∫ x, f x * locDens θ Ω G x) - localEnergy θ Ω G f|
      ≤ C * size Ω G * ∫ q, ‖𝓕 (fun x => (f x : ℂ)) q‖ * qWeight q := by
  obtain ⟨C₁, hC₁, hgm⟩ := gMinus_multiplier (d := d) hd
  obtain ⟨C₂, hC₂, hgp⟩ := gPlus_multiplier (d := d) hd
  refine ⟨C₁ + C₂ / 2, by linarith, fun θ hθ Ω hΩ hvol ι _ G hG f hf => ?_⟩
  let fc : E d → ℂ := fun x => (f x : ℂ)
  let gc : E d → ℂ := fun ξ => (gMinus θ ξ : ℂ)
  have hloc_split := integral_mul_locDens_eq (θ := θ) hvol hG hf
  have hlocal_split := localEnergy_eq (θ := θ) hΩ hG hf
  set SG : ℝ := ∑ l, ((∫ x, f x * ‖filt (gPlus θ) (G l) x‖ ^ 2)
    - (∫ x, f x * ‖filt (gMinus θ) (G l) x‖ ^ 2)
    - ∫ x, (f x * (gradSq (G l) x - θ * ‖G l x‖ ^ 2)
        + 1 / 2 * ∑ i, pd i f x * pd i (fun y => ‖G l y‖ ^ 2) x))
  set Ssea : ℝ := (∫ x, f x * ∫ y in Ω, ‖𝓕⁻ gc (x - y)‖ ^ 2) - seaEnergy d θ * ∫ x in Ω, f x
  have herr_eq : (∫ x, f x * locDens θ Ω G x) - localEnergy θ Ω G f = SG + Ssea := by
    rw [hloc_split, hlocal_split]
    simp only [SG, Ssea, gc, Finset.sum_sub_distrib]
    ring
  set A : ℝ := size Ω G
  have hmass_nn : ∀ l, 0 ≤ mass (G l) := fun l => integral_nonneg fun x => sq_nonneg _
  have henergy_nn : ∀ l, 0 ≤ energy (G l) := fun l =>
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hvol_le_A : volume.real Ω ≤ A := by
    unfold A size
    have hsum_nn : 0 ≤ ∑ l, (mass (G l) + energy (G l)) :=
      Finset.sum_nonneg fun l _ => add_nonneg (hmass_nn l) (henergy_nn l)
    linarith
  have hqW_int : Integrable (fun q : E d => ‖𝓕 fc q‖ * qWeight q) :=
    integrable_fourier_mul_qWeight hf
  have hqW_int_nn : 0 ≤ ∫ q : E d, ‖𝓕 fc q‖ * qWeight q :=
    integral_nonneg fun q => mul_nonneg (norm_nonneg _) (qWeight_nonneg q)
  have hSsea_bound : |Ssea| ≤ (1 / 2 * C₁) * A * ∫ q : E d, ‖𝓕 fc q‖ * qWeight q := by
    have h1 := sea_term hf hΩ hvol (by omega) θ
    have h2 : ∫ q : E d, ‖𝓕 fc q‖ * ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2
        ≤ C₁ * ∫ q : E d, ‖𝓕 fc q‖ * qWeight q := by
      rw [← integral_const_mul]
      refine integral_mono (integrable_fourier_mul_gMinus_diff hf θ) (hqW_int.const_mul C₁) fun q => ?_
      have hgm_q := (hgm θ hθ q).2
      calc ‖𝓕 fc q‖ * ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2
          ≤ ‖𝓕 fc q‖ * (C₁ * qWeight q) := mul_le_mul_of_nonneg_left hgm_q (norm_nonneg _)
        _ = C₁ * (‖𝓕 fc q‖ * qWeight q) := by ring
    calc |Ssea|
        ≤ 1 / 2 * volume.real Ω * ∫ q : E d, ‖𝓕 fc q‖ * ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 := h1
      _ ≤ 1 / 2 * volume.real Ω * (C₁ * ∫ q : E d, ‖𝓕 fc q‖ * qWeight q) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      _ = (1 / 2 * C₁) * volume.real Ω * ∫ q : E d, ‖𝓕 fc q‖ * qWeight q := by ring
      _ ≤ (1 / 2 * C₁) * A * ∫ q : E d, ‖𝓕 fc q‖ * qWeight q := by
          refine mul_le_mul_of_nonneg_right ?_ hqW_int_nn
          exact mul_le_mul_of_nonneg_left hvol_le_A (by positivity)
  have hSG_bound : |SG| ≤ (1 / 2 * (C₁ + C₂)) * A * ∫ q : E d, ‖𝓕 fc q‖ * qWeight q :=
    local_error_G_bound hΩ hvol hG hf (hgm θ hθ) (hgp θ hθ)
  rw [herr_eq]
  calc |SG + Ssea|
      ≤ |SG| + |Ssea| := abs_add_le SG Ssea
    _ ≤ (1 / 2 * (C₁ + C₂)) * A * (∫ q : E d, ‖𝓕 fc q‖ * qWeight q)
        + (1 / 2 * C₁) * A * (∫ q : E d, ‖𝓕 fc q‖ * qWeight q) := add_le_add hSG_bound hSsea_bound
    _ = (C₁ + C₂ / 2) * A * ∫ q : E d, ‖𝓕 fc q‖ * qWeight q := by ring

end OptimalBalls

end
