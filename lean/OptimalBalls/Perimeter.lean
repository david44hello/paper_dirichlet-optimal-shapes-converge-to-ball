-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.VLower

/-! # The perimeter: bounds by translations, and the ball -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-! ### Arithmetic -/

private lemma pow_sub_le' {a c : ℝ} (hc : 0 ≤ c) (h : c ≤ a) (k : ℕ) :
    a ^ (k + 1) - c ^ (k + 1) ≤ ((k : ℝ) + 1) * (a - c) * a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : 0 ≤ a := hc.trans h
    have h1 : c ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hc h _
    have h2 := mul_le_mul_of_nonneg_left ih ha
    have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 h)
    push_cast
    calc a ^ (k + 1 + 1) - c ^ (k + 1 + 1)
        = a * (a ^ (k + 1) - c ^ (k + 1)) + c ^ (k + 1) * (a - c) := by ring
      _ ≤ a * (((k : ℝ) + 1) * (a - c) * a ^ k) + a ^ (k + 1) * (a - c) := add_le_add h2 h3
      _ = ((k : ℝ) + 1 + 1) * (a - c) * a ^ (k + 1) := by ring

private lemma arith_shell {r R b : ℝ} (hd : 1 ≤ d) (hb : 0 ≤ b) (h1 : 1 < R * r) :
    (R * r + 1) ^ d * b - (R * r - 1) ^ d * b ≤ b * (2 * d * (2 * r) ^ (d - 1)) * R ^ (d - 1) := by
  have h2 : (R * r + 1) ^ d - (R * r - 1) ^ d ≤ (d : ℝ) * 2 * (R * r + 1) ^ (d - 1) := by
    have h3 := pow_sub_le' (a := R * r + 1) (c := R * r - 1) (by linarith) (by linarith) (d - 1)
    have h4 : ((d - 1 : ℕ) : ℝ) + 1 = d := by
      have : ((d - 1 + 1 : ℕ) : ℝ) = d := by rw [Nat.sub_add_cancel hd]
      rw [← this]; push_cast; ring
    rw [Nat.sub_add_cancel hd, h4] at h3
    refine h3.trans (le_of_eq ?_)
    ring
  have h5 : (R * r + 1) ^ (d - 1) ≤ (2 * r) ^ (d - 1) * R ^ (d - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h6 : (d : ℝ) * 2 * (R * r + 1) ^ (d - 1) ≤ (d : ℝ) * 2 * ((2 * r) ^ (d - 1) * R ^ (d - 1)) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  calc (R * r + 1) ^ d * b - (R * r - 1) ^ d * b
      = b * ((R * r + 1) ^ d - (R * r - 1) ^ d) := by ring
    _ ≤ b * ((d : ℝ) * 2 * ((2 * r) ^ (d - 1) * R ^ (d - 1))) :=
      mul_le_mul_of_nonneg_left (h2.trans h6) hb
    _ = b * (2 * d * (2 * r) ^ (d - 1)) * R ^ (d - 1) := by ring

private lemma arith_two {R P I C M₁ V M : ℝ} (hR : 0 < R) (hP : 0 < P) (hC : 0 < C) (hM₁ : 0 ≤ M₁)
    (h : R⁻¹ * (P * R * I) ≤ C * (1 + R⁻¹ * M₁) * V) (hV : V ≤ M * P) :
    I ≤ C * (1 + R⁻¹ * M₁) * M := by
  have h0 : 0 ≤ C * (1 + R⁻¹ * M₁) := by positivity
  have h1 : R⁻¹ * (P * R * I) = P * I := by field_simp
  have h2 := mul_le_mul_of_nonneg_left hV h0
  refine le_of_mul_le_mul_left ?_ hP
  calc P * I ≤ C * (1 + R⁻¹ * M₁) * (M * P) := by rw [← h1]; exact h.trans h2
    _ = P * (C * (1 + R⁻¹ * M₁) * M) := by ring

private lemma arith_three {D r P : ℝ} (hr : 0 < r) (hP : 0 ≤ P)
    (h : ∀ δ : ℝ, 0 < δ → D / (r * (1 + δ)) ≤ P) : D / r ≤ P := by
  rw [div_le_iff₀ hr]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : 0 < P * r + 1 := by positivity
  have hδ : 0 < ε / (P * r + 1) := by positivity
  have h2 := h _ hδ
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : P * r * (ε / (P * r + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ h1]
    nlinarith
  calc D ≤ P * (r * (1 + ε / (P * r + 1))) := h2
    _ = P * r + P * r * (ε / (P * r + 1)) := by ring
    _ ≤ P * r + ε := by linarith

/-! ### Balls -/

private lemma mem_dilate' {R : ℝ} {A : Set (E d)} {x : E d} : x ∈ dilate R A ↔ R⁻¹ • x ∈ A := Iff.rfl

private lemma mem_translate' {A : Set (E d)} {y x : E d} : x ∈ translate A y ↔ x - y ∈ A := Iff.rfl

private lemma ball_real_pos : 0 < volume.real (Metric.ball (0 : E d) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E d) one_pos).ne' measure_ball_lt_top.ne

private lemma ball_real {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball (0 : E d) r) = r ^ d * volume.real (Metric.ball (0 : E d) 1) := by
  simp only [measureReal_def]
  rw [Measure.addHaar_ball_of_pos volume (0 : E d) hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]

private lemma radius_pos : 0 < unitRadius d := by
  unfold unitRadius
  exact Real.rpow_pos_of_pos ball_real_pos _

private lemma radius_pow (hd : 1 ≤ d) :
    unitRadius d ^ d = (volume.real (Metric.ball (0 : E d) 1))⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : ∀ b : ℝ, 0 < b → (b ^ (-(1 : ℝ) / d)) ^ d = b⁻¹ := by
    intro b hb
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, div_mul_cancel₀ _ hd0, Real.rpow_neg_one]
  unfold unitRadius
  exact key _ ball_real_pos

private lemma volume_ball_aux (hd : 1 ≤ d) : volume (unitBall d) = 1 := by
  have hb : 0 < volume.real (Metric.ball (0 : E d) 1) := ball_real_pos
  have e : volume (Metric.ball (0 : E d) 1) = ENNReal.ofReal (volume.real (Metric.ball (0 : E d) 1)) :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  unfold unitBall
  rw [Measure.addHaar_ball_of_pos volume (0 : E d) radius_pos, finrank_euclideanSpace_fin, radius_pow hd, e,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hb.le), inv_mul_cancel₀ hb.ne', ENNReal.ofReal_one]

private lemma dilate_ball {R : ℝ} (hR : 0 < R) (r : ℝ) :
    dilate R (Metric.ball (0 : E d) r) = Metric.ball (0 : E d) (R * r) := by
  ext x
  have h : ‖R⁻¹ • x‖ = R⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  rw [mem_dilate', mem_ball_zero_iff, mem_ball_zero_iff, h, inv_mul_lt_iff₀ hR]

private lemma ball_symmDiff_subset (s : ℝ) {z : E d} (hz : ‖z‖ ≤ 1) :
    symmDiff (Metric.ball (0 : E d) s) (translate (Metric.ball (0 : E d) s) z)
      ⊆ Metric.ball (0 : E d) (s + 1) \ Metric.ball (0 : E d) (s - 1) := by
  intro x hx
  have h1 : x ∈ translate (Metric.ball (0 : E d) s) z ↔ ‖x - z‖ < s := by
    rw [mem_translate', mem_ball_zero_iff]
  have h2 : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by simpa using norm_add_le (x - z) z
  have h3 : ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
  rw [Set.mem_symmDiff, h1, mem_ball_zero_iff] at hx
  have h4 : ‖x‖ < s + 1 ∧ s - 1 ≤ ‖x‖ := by
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩
    · have b' := not_lt.1 b
      constructor <;> linarith
    · have b' := not_lt.1 b
      constructor <;> linarith
  exact ⟨mem_ball_zero_iff.2 h4.1, fun h => absurd (mem_ball_zero_iff.1 h) (not_lt.2 h4.2)⟩

/-! ### The divergence -/

private lemma divergence_scale {φ : E d → E d} (hφ : ContDiff ℝ 1 φ) (c : ℝ) (x : E d) :
    divergence (fun y => φ (c • y)) x = c * divergence φ (c • x) := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ (c • x)) (c • x) :=
    ((hφ.differentiable one_ne_zero) (c • x)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E d => c • y) (c • ContinuousLinearMap.id ℝ (E d)) x :=
    (c • ContinuousLinearMap.id ℝ (E d)).hasFDerivAt
  have h3 : fderiv ℝ (fun y => φ (c • y)) x
      = (fderiv ℝ φ (c • x)).comp (c • ContinuousLinearMap.id ℝ (E d)) := (h1.comp x h2).fderiv
  simp only [divergence, pd, h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (fderiv ℝ φ (c • x) (c • EuclideanSpace.single i (1 : ℝ))) i = _
  rw [map_smul, PiLp.smul_apply, smul_eq_mul]

private lemma continuous_divergence {φ : E d → E d} (hφ : ContDiff ℝ 1 φ) : Continuous (divergence φ) := by
  have h1 : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  change Continuous fun x => ∑ i, (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i
  refine continuous_finsetSum _ fun i _ => ?_
  have h2 : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) :=
    h1.clm_apply continuous_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h2

private lemma divergence_facts {φ : E d → E d} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (divergence φ) ∧ ∃ ρ M : ℝ, 0 ≤ M ∧ (∀ x, |divergence φ x| ≤ M) ∧
      ∀ x, x ∉ Metric.ball (0 : E d) ρ → divergence φ x = 0 := by
  have h0 : ∀ x, x ∉ tsupport φ → divergence φ x = 0 := by
    intro x hx
    have h : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp [divergence, pd, h]
  have hcont := continuous_divergence hφ
  have hK : IsCompact (tsupport φ) := hc
  have hs : HasCompactSupport (divergence φ) := HasCompactSupport.intro hK h0
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hs
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_ball (0 : E d)
  refine ⟨hcont.integrable_of_hasCompactSupport hs, ρ, M, (norm_nonneg _).trans (hM 0), fun x => ?_,
    fun x hx => h0 x fun h => hx (hρ h)⟩
  rw [← Real.norm_eq_abs]
  exact hM x

/-! ### Integrals over sets -/

private lemma setIntegral_diff_le {g : E d → ℝ} (hg : Integrable g) {B A : Set (E d)} (hB : MeasurableSet B)
    (hA : MeasurableSet A) {ρ M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |g x| ≤ M)
    (h0 : ∀ x, x ∉ Metric.ball (0 : E d) ρ → g x = 0) :
    ‖(∫ x in B, g x) - ∫ x in A, g x‖ ≤ M * volume.real (symmDiff B A ∩ Metric.ball (0 : E d) ρ) := by
  have hS : MeasurableSet (symmDiff B A ∩ Metric.ball (0 : E d) ρ) := (hB.symmDiff hA).inter measurableSet_ball
  have hsub : symmDiff B A ∩ Metric.ball (0 : E d) ρ ⊆ Metric.ball (0 : E d) ρ := fun x hx => hx.2
  have hbf : volume (Metric.ball (0 : E d) ρ) < ⊤ := measure_ball_lt_top
  have hSf : volume (symmDiff B A ∩ Metric.ball (0 : E d) ρ) ≠ ⊤ := ((measure_mono hsub).trans_lt hbf).ne
  have h1 : Integrable ((symmDiff B A ∩ Metric.ball (0 : E d) ρ).indicator fun _ => M) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hSf)
  have h2 : ∀ x, ‖B.indicator g x - A.indicator g x‖
      ≤ (symmDiff B A ∩ Metric.ball (0 : E d) ρ).indicator (fun _ => M) x := by
    intro x
    have hnn : 0 ≤ (symmDiff B A ∩ Metric.ball (0 : E d) ρ).indicator (fun _ => M) x :=
      Set.indicator_nonneg (fun _ _ => hM0) x
    by_cases hx : x ∈ Metric.ball (0 : E d) ρ
    · by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ A
      · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxA, sub_self, norm_zero]
        exact hnn
      · have hxS : x ∈ symmDiff B A ∩ Metric.ball (0 : E d) ρ := ⟨Set.mem_symmDiff.2 (Or.inl ⟨hxB, hxA⟩), hx⟩
        rw [Set.indicator_of_mem hxB, Set.indicator_of_notMem hxA, Set.indicator_of_mem hxS, sub_zero,
          Real.norm_eq_abs]
        exact hM x
      · have hxS : x ∈ symmDiff B A ∩ Metric.ball (0 : E d) ρ := ⟨Set.mem_symmDiff.2 (Or.inr ⟨hxA, hxB⟩), hx⟩
        rw [Set.indicator_of_notMem hxB, Set.indicator_of_mem hxA, Set.indicator_of_mem hxS, zero_sub, norm_neg,
          Real.norm_eq_abs]
        exact hM x
      · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxA, sub_self, norm_zero]
        exact hnn
    · have h3 : ∀ D : Set (E d), D.indicator g x = 0 := by
        intro D
        by_cases h : x ∈ D
        · rw [Set.indicator_of_mem h, h0 x hx]
        · rw [Set.indicator_of_notMem h]
      rw [h3 B, h3 A, sub_self, norm_zero]
      exact hnn
  have h4 := norm_integral_le_of_norm_le h1 (Eventually.of_forall h2)
  rw [integral_indicator_const M hS, smul_eq_mul, integral_sub (hg.indicator hB) (hg.indicator hA),
    integral_indicator hB, integral_indicator hA] at h4
  rw [mul_comm]
  exact h4

private lemma measurable_dilate {R : ℝ} {B : Set (E d)} (hB : MeasurableSet B) : MeasurableSet (dilate R B) := by
  have h : Measurable fun x : E d => R⁻¹ • x := (continuous_const_smul R⁻¹).measurable
  exact h hB

private lemma setIntegral_dilate {R : ℝ} (hR : 0 < R) {B : Set (E d)} (hB : MeasurableSet B) (g : E d → ℝ) :
    ∫ x in dilate R B, g (R⁻¹ • x) = R ^ d * ∫ x in B, g x := by
  have h1 : (dilate R B).indicator (fun x => g (R⁻¹ • x)) = fun x => B.indicator g (R⁻¹ • x) := by
    funext x
    by_cases h : R⁻¹ • x ∈ B
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (mem_dilate'.2 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (mem_dilate'.1 h')]
  rw [← integral_indicator (measurable_dilate hB), h1, Measure.integral_comp_inv_smul volume (B.indicator g) R,
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hR d), smul_eq_mul, integral_indicator hB]

/-- A set whose dilations have a surface-scaled `V` that stays bounded has finite perimeter; for a sequence of sets
with a limit in `L¹_loc`. -/
theorem perimeter_le_of_vExc (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ → ℝ) (En : ℕ → Set (E d)) (A : Set (E d))
    (M : ℝ), Tendsto R atTop atTop → (∀ n, MeasurableSet (En n)) → (∀ n, volume (En n) ≠ ⊤) → MeasurableSet A →
    TendstoL1loc En A → (∀ᶠ n in atTop, vExc (dilate (R n) (En n)) ≤ M * R n ^ (d - 1)) →
    perimeter A ≤ ENNReal.ofReal (C * M) := by
  obtain ⟨C, hC, hdiv⟩ := integral_divergence_le (d := d) hd
  refine ⟨C, hC, fun R En A M hR hEm hEv hA hL hV => ?_⟩
  unfold perimeter
  refine iSup_le ?_
  rintro ⟨φ, hφ, hc, hb⟩
  refine ENNReal.ofReal_le_ofReal ?_
  change ∫ x in A, divergence φ x ≤ C * M
  obtain ⟨hint, ρ, M₁, hM₁0, hM₁, hρ⟩ := divergence_facts hφ hc
  have key : ∀ᶠ n in atTop, ∫ x in En n, divergence φ x ≤ C * (1 + (R n)⁻¹ * M₁) * M := by
    filter_upwards [hV, hR.eventually_gt_atTop 0] with n hn hRn
    have hvol : volume (dilate (R n) (En n)) ≠ ⊤ := by
      rw [volume_dilate hRn]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hEv n)
    have hbd : ∀ x, |divergence (fun y => φ ((R n)⁻¹ • y)) x| ≤ (R n)⁻¹ * M₁ := by
      intro x
      rw [divergence_scale hφ, abs_mul, abs_of_pos (inv_pos.2 hRn)]
      exact mul_le_mul_of_nonneg_left (hM₁ _) (inv_pos.2 hRn).le
    have h := hdiv (dilate (R n) (En n)) (measurable_dilate (hEm n)) hvol (fun y => φ ((R n)⁻¹ • y))
      (hφ.comp (contDiff_const_smul (R n)⁻¹)) (hc.comp_smul (inv_ne_zero hRn.ne')) (fun x => hb _)
      ((R n)⁻¹ * M₁) hbd
    have h1 : ∫ x in dilate (R n) (En n), divergence (fun y => φ ((R n)⁻¹ • y)) x
        = (R n)⁻¹ * (R n ^ (d - 1) * R n * ∫ x in En n, divergence φ x) := by
      have h2 : ∫ x in dilate (R n) (En n), divergence (fun y => φ ((R n)⁻¹ • y)) x
          = ∫ x in dilate (R n) (En n), (R n)⁻¹ * divergence φ ((R n)⁻¹ • x) :=
        integral_congr_ae (Eventually.of_forall fun x => divergence_scale hφ _ x)
      rw [h2, integral_const_mul, setIntegral_dilate hRn (hEm n) (divergence φ), ← pow_succ,
        Nat.sub_add_cancel hd]
    rw [h1] at h
    exact arith_two hRn (pow_pos hRn _) hC hM₁0 h hn
  have hlim : Tendsto (fun n => ∫ x in En n, divergence φ x) atTop (𝓝 (∫ x in A, divergence φ x)) := by
    have h1 : Tendsto (fun n => volume.real (symmDiff (En n) A ∩ Metric.ball (0 : E d) ρ)) atTop (𝓝 0) := by
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hL ρ)
      rw [ENNReal.toReal_zero] at h2
      exact h2
    have h3 : Tendsto (fun n => M₁ * volume.real (symmDiff (En n) A ∩ Metric.ball (0 : E d) ρ)) atTop (𝓝 0) := by
      have h4 := h1.const_mul M₁
      rwa [mul_zero] at h4
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => setIntegral_diff_le hint (hEm n) hA hM₁0 hM₁ hρ) h3)
  have hlim2 : Tendsto (fun n => C * (1 + (R n)⁻¹ * M₁) * M) atTop (𝓝 (C * M)) := by
    have hi : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
    have h1 := (((hi.mul_const M₁).const_add 1).const_mul C).mul_const M
    have e : C * (1 + 0 * M₁) * M = C * M := by ring
    rwa [e] at h1
  exact le_of_tendsto_of_tendsto hlim hlim2 key

theorem volume_unitBall (hd : 1 ≤ d) : volume (unitBall d) = 1 := volume_ball_aux hd

theorem unitRadius_pos (hd : 1 ≤ d) : 0 < unitRadius d := radius_pos

theorem perimeter_unitBall_lt_top (hd : 1 ≤ d) : perimeter (unitBall d) < ⊤ := by
  obtain ⟨C, hC, h⟩ := perimeter_le_of_vExc (d := d) hd
  have hr : 0 < unitRadius d := radius_pos
  have hb : 0 < volume.real (Metric.ball (0 : E d) 1) := ball_real_pos
  have hR : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hmeas : MeasurableSet (unitBall d) := measurableSet_ball
  have hfin : volume (unitBall d) ≠ ⊤ := measure_ball_lt_top.ne
  have hL : TendstoL1loc (fun _ : ℕ => unitBall d) (unitBall d) := by
    intro ρ
    simp [symmDiff_self]
  refine (h (fun n : ℕ => (n : ℝ) + 1) (fun _ => unitBall d) (unitBall d)
    (volume.real (Metric.ball (0 : E d) 1) * (2 * d * (2 * unitRadius d) ^ (d - 1))
      * volume.real (Metric.closedBall (0 : E d) 1))
    hR (fun _ => hmeas) (fun _ => hfin) hmeas hL ?_).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [hR.eventually_gt_atTop (1 / unitRadius d)] with n hn
  change vExc (dilate ((n : ℝ) + 1) (unitBall d))
    ≤ volume.real (Metric.ball (0 : E d) 1) * (2 * d * (2 * unitRadius d) ^ (d - 1))
      * volume.real (Metric.closedBall (0 : E d) 1) * ((n : ℝ) + 1) ^ (d - 1)
  have hRn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs : 1 < ((n : ℝ) + 1) * unitRadius d := (div_lt_iff₀ hr).1 hn
  have hD : dilate ((n : ℝ) + 1) (unitBall d) = Metric.ball (0 : E d) (((n : ℝ) + 1) * unitRadius d) :=
    dilate_ball hRn _
  rw [hD]
  generalize ((n : ℝ) + 1) = R at hRn hs ⊢
  have hK : ∀ z ∈ Metric.closedBall (0 : E d) 1,
      ‖volume.real (symmDiff (Metric.ball (0 : E d) (R * unitRadius d))
        (translate (Metric.ball (0 : E d) (R * unitRadius d)) z))‖
      ≤ volume.real (Metric.ball (0 : E d) 1) * (2 * d * (2 * unitRadius d) ^ (d - 1)) * R ^ (d - 1) := by
    intro z hz
    have hsub := ball_symmDiff_subset (R * unitRadius d) (mem_closedBall_zero_iff.1 hz)
    have hne : volume (Metric.ball (0 : E d) (R * unitRadius d + 1) \ Metric.ball (0 : E d) (R * unitRadius d - 1))
        ≠ ⊤ := by
      have h1 : Metric.ball (0 : E d) (R * unitRadius d + 1) \ Metric.ball (0 : E d) (R * unitRadius d - 1)
          ⊆ Metric.ball (0 : E d) (R * unitRadius d + 1) := fun x hx => hx.1
      have h2 : volume (Metric.ball (0 : E d) (R * unitRadius d + 1)) < ⊤ := measure_ball_lt_top
      exact ((measure_mono h1).trans_lt h2).ne
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine (measureReal_mono hsub hne).trans ?_
    rw [measureReal_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball measure_ball_lt_top.ne,
      ball_real (r := R * unitRadius d + 1) (by linarith), ball_real (r := R * unitRadius d - 1) (by linarith)]
    exact arith_shell hd hb.le hs
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure (E d)))
    (measure_closedBall_lt_top (x := (0 : E d)) (r := 1)) hK
  unfold vExc
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine h1.trans (le_of_eq ?_)
  ring

private lemma field_exists {r q : ℝ} (hr : 0 < r) (hrq : r < q) :
    ∃ φ : E d → E d, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ x, ‖φ x‖ ≤ 1) ∧
      ∀ x ∈ Metric.ball (0 : E d) r, divergence φ x = d * q⁻¹ := by
  have hq : 0 < q := hr.trans hrq
  obtain ⟨f, hfin, hfout⟩ : ∃ f : ContDiffBump (0 : E d), f.rIn = r ∧ f.rOut = q :=
    ⟨⟨r, q, hr, hrq⟩, rfl, rfl⟩
  have hzero : ∀ x : E d, q ≤ ‖x‖ → f x = 0 := by
    intro x hx
    refine f.zero_of_le_dist ?_
    rw [hfout, dist_zero_right]
    exact hx
  refine ⟨fun x => (f x * q⁻¹) • x, ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ 1 (fun x : E d => f x) := by exact_mod_cast (f.contDiff (n := 1))
    exact (h1.mul contDiff_const).smul contDiff_id
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : E d) q) fun x hx => ?_
    have h1 : q ≤ ‖x‖ := by
      by_contra h2
      exact hx (mem_closedBall_zero_iff.2 (not_le.1 h2).le)
    simp [hzero x h1]
  · intro x
    change ‖(f x * q⁻¹) • x‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg f.nonneg (inv_pos.2 hq).le), mul_assoc]
    rcases le_total q ‖x‖ with h | h
    · rw [hzero x h, zero_mul]
      exact zero_le_one
    · have h1 : q⁻¹ * ‖x‖ ≤ 1 := inv_mul_le_one_of_le₀ h hq.le
      exact mul_le_one₀ f.le_one (mul_nonneg (inv_pos.2 hq).le (norm_nonneg x)) h1
  · intro x hx
    have h1 : (fun y : E d => (f y * q⁻¹) • y) =ᶠ[𝓝 x] fun y => q⁻¹ • y := by
      have h2 : ∀ᶠ y in 𝓝 x, f y = 1 := by
        rw [← hfin] at hx
        filter_upwards [f.eventuallyEq_one_of_mem_ball hx] with y hy
        simpa using hy
      filter_upwards [h2] with y hy
      change (f y * q⁻¹) • y = q⁻¹ • y
      rw [hy, one_mul]
    have h2 : HasFDerivAt (fun y : E d => q⁻¹ • y) (q⁻¹ • ContinuousLinearMap.id ℝ (E d)) x :=
      (q⁻¹ • ContinuousLinearMap.id ℝ (E d)).hasFDerivAt
    have h3 : fderiv ℝ (fun y : E d => (f y * q⁻¹) • y) x = q⁻¹ • ContinuousLinearMap.id ℝ (E d) :=
      h1.fderiv_eq.trans h2.fderiv
    have h4 : ∀ i : Fin d, (pd i (fun y : E d => (f y * q⁻¹) • y) x) i = q⁻¹ := by
      intro i
      unfold pd
      rw [h3]
      change (q⁻¹ • EuclideanSpace.single i (1 : ℝ) : E d) i = q⁻¹
      rw [PiLp.smul_apply]
      simp
    simp only [divergence, h4]
    simp

theorem perimeter_unitBall_ge (hd : 1 ≤ d) : (d : ℝ) / unitRadius d ≤ (perimeter (unitBall d)).toReal := by
  have hr : 0 < unitRadius d := radius_pos
  refine arith_three hr ENNReal.toReal_nonneg fun δ hδ => ?_
  have hrq : unitRadius d < unitRadius d * (1 + δ) := by nlinarith [mul_pos hr hδ]
  obtain ⟨φ, h1, h2, h3, h4⟩ := field_exists (d := d) hr hrq
  have h5 : ∫ x in unitBall d, divergence φ x = d / (unitRadius d * (1 + δ)) := by
    have h6 : ∫ x in unitBall d, divergence φ x
        = ∫ _ in unitBall d, (d : ℝ) * (unitRadius d * (1 + δ))⁻¹ :=
      setIntegral_congr_fun measurableSet_ball fun x hx => h4 x hx
    rw [h6, setIntegral_const, measureReal_def, volume_ball_aux hd, ENNReal.toReal_one, one_smul, div_eq_mul_inv]
  rw [← ENNReal.ofReal_le_iff_le_toReal (perimeter_unitBall_lt_top hd).ne, ← h5]
  unfold perimeter
  exact le_iSup (fun φ : {φ : E d → E d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1} =>
    ENNReal.ofReal (∫ x in unitBall d, divergence φ.1 x)) ⟨φ, h1, h2, h3⟩

end OptimalBalls

end
