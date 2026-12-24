-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Defs

/-! # The kernel `J_θ(K)` of the excess and its lower bound -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- `J_θ(K) = ∫ 1(p² < θ < (p+K)²) min(θ - p², (p+K)² - θ) dp`. -/
def surfKernel (d : ℕ) (θ : ℝ) (K : E d) : ℝ :=
  ∫ ξ : E d, {ξ : E d | kin ξ < θ ∧ θ < kin (ξ + K)}.indicator (fun ξ => min (θ - kin ξ) (kin (ξ + K) - θ)) ξ

/-- The part of the cone around `K` with momentum at most `r`. -/
private def cone (K : E d) (r : ℝ) : Set (E d) :=
  {ξ : E d | ‖ξ‖ * ‖K‖ / 2 ≤ inner ℝ ξ K ∧ 2 * Real.pi * ‖ξ‖ ≤ r}

private lemma mem_cone (K : E d) (r : ℝ) (ξ : E d) :
    ξ ∈ cone K r ↔ (‖ξ‖ * ‖K‖ / 2 ≤ inner ℝ ξ K ∧ 2 * Real.pi * ‖ξ‖ ≤ r) := Iff.rfl

private lemma kin_add (ξ K : E d) :
    kin (ξ + K) = kin ξ + 2 * ((2 * Real.pi) ^ 2 * inner ℝ ξ K) + kin K := by
  have h := norm_add_sq_real ξ K
  unfold kin
  rw [mul_pow, h]
  ring

private lemma continuous_kin : Continuous (fun ξ : E d => kin ξ) := by
  unfold kin
  fun_prop

private lemma continuous_kin_add (K : E d) : Continuous (fun ξ : E d => kin (ξ + K)) := by
  unfold kin
  fun_prop

private lemma measurableSet_cone (K : E d) (r : ℝ) : MeasurableSet (cone K r) := by
  have h1 : IsClosed {ξ : E d | ‖ξ‖ * ‖K‖ / 2 ≤ inner ℝ ξ K} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {ξ : E d | 2 * Real.pi * ‖ξ‖ ≤ r} :=
    isClosed_le (by fun_prop) continuous_const
  have h : cone K r = {ξ : E d | ‖ξ‖ * ‖K‖ / 2 ≤ inner ℝ ξ K} ∩ {ξ : E d | 2 * Real.pi * ‖ξ‖ ≤ r} := by
    ext ξ
    exact Iff.rfl
  rw [h]
  exact (h1.inter h2).measurableSet

private lemma norm_le_of_two_pi {x r : ℝ} (hx : 0 ≤ x) (h : 2 * Real.pi * x ≤ r) : x ≤ r := by
  have h3 := Real.pi_gt_three
  nlinarith [mul_nonneg (sub_nonneg.2 h3.le) hx]

private lemma cone_ne_top (K : E d) (r : ℝ) : volume (cone K r) ≠ ⊤ := by
  have hsub : cone K r ⊆ Metric.closedBall (0 : E d) r := by
    intro ξ hξ
    rw [mem_closedBall_zero_iff]
    exact norm_le_of_two_pi (norm_nonneg ξ) ((mem_cone K r ξ).1 hξ).2
  exact measure_ne_top_of_subset hsub measure_closedBall_lt_top.ne

private lemma scale_iff {r n k I P : ℝ} (hr : 0 < r) :
    (n * k / 2 ≤ I ∧ P * n ≤ r) ↔ (r⁻¹ * n * k / 2 ≤ r⁻¹ * I ∧ P * (r⁻¹ * n) ≤ 1) := by
  have hi : 0 < r⁻¹ := inv_pos.2 hr
  have hri : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  have e : ∀ x : ℝ, r * (r⁻¹ * x) = x := fun x => mul_inv_cancel_left₀ hr.ne' x
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := mul_le_mul_of_nonneg_left h1 hi.le
    have h4 := mul_le_mul_of_nonneg_left h2 hi.le
    rw [hri] at h4
    refine ⟨?_, ?_⟩
    · calc r⁻¹ * n * k / 2 = r⁻¹ * (n * k / 2) := by ring
        _ ≤ _ := h3
    · calc P * (r⁻¹ * n) = r⁻¹ * (P * n) := by ring
        _ ≤ _ := h4
  · rintro ⟨h1, h2⟩
    have h3 := mul_le_mul_of_nonneg_left h1 hr.le
    have h4 := mul_le_mul_of_nonneg_left h2 hr.le
    rw [e] at h3
    rw [mul_one] at h4
    refine ⟨?_, ?_⟩
    · calc n * k / 2 = r * (r⁻¹ * (n * k / 2)) := (e _).symm
        _ = r * (r⁻¹ * n * k / 2) := by ring
        _ ≤ _ := h3
    · calc P * n = r * (r⁻¹ * (P * n)) := (e _).symm
        _ = r * (P * (r⁻¹ * n)) := by ring
        _ ≤ _ := h4

open scoped Pointwise in
private lemma cone_vol (K : E d) {r : ℝ} (hr : 0 < r) :
    volume.real (cone K r) = r ^ d * volume.real (cone K 1) := by
  have h : cone K r = r • cone K 1 := by
    ext ξ
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_cone, mem_cone, norm_smul,
      real_inner_smul_left, Real.norm_of_nonneg (inv_pos.2 hr).le]
    exact scale_iff hr
  have h2 : volume (r • cone K 1) = ENNReal.ofReal (r ^ d) * volume (cone K 1) := by
    rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr d)]
  rw [h, measureReal_def volume (r • cone K 1), h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hr d).le,
    ← measureReal_def]

private lemma ball_subset_cone (K : E d) (hK : K ≠ 0) :
    ∃ x : E d, Metric.ball x (1 / (8 * Real.pi)) ⊆ cone K 1 := by
  have hk : 0 < ‖K‖ := norm_pos_iff.2 hK
  have hpi := Real.pi_pos
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 / (8 * Real.pi) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : 8 * Real.pi * q = 1 := by rw [hq]; field_simp
  rw [← hq]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 3 * q / ‖K‖ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcK : c * ‖K‖ = 3 * q := by rw [hc]; field_simp
  refine ⟨c • K, ?_⟩
  intro ξ hξ
  rw [mem_ball_iff_norm] at hξ
  obtain ⟨v, rfl⟩ : ∃ v : E d, ξ = c • K + v := ⟨ξ - c • K, (add_sub_cancel _ _).symm⟩
  rw [add_sub_cancel_left] at hξ
  have hn : ‖c • K + v‖ ≤ 4 * q := by
    have h1 := norm_add_le (c • K) v
    rw [norm_smul, Real.norm_of_nonneg hc0, hcK] at h1
    linarith
  have hin : inner ℝ (c • K + v) K = 3 * q * ‖K‖ + inner ℝ v K := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← hcK]
    ring
  have hi : -(‖v‖ * ‖K‖) ≤ inner ℝ v K := (abs_le.1 (abs_real_inner_le_norm v K)).1
  have h1 := mul_le_mul_of_nonneg_right hn hk.le
  have h2 := mul_le_mul_of_nonneg_right hξ.le hk.le
  rw [mem_cone, hin]
  refine ⟨by linarith, ?_⟩
  have h3 := mul_le_mul_of_nonneg_left hn hpi.le
  linarith

private lemma cone_one_ge (K : E d) (hK : K ≠ 0) :
    volume.real (Metric.ball (0 : E d) (1 / (8 * Real.pi))) ≤ volume.real (cone K 1) := by
  obtain ⟨x, hx⟩ := ball_subset_cone K hK
  rw [← Measure.addHaar_real_ball_center volume x (1 / (8 * Real.pi))]
  exact measureReal_mono hx (cone_ne_top K 1)

private lemma pow_diff (n : ℕ) {s t : ℝ} (hs : 1 / 2 ≤ s) (hst : s ≤ t) :
    (1 / 2 : ℝ) ^ n * (t - s) ≤ t ^ (n + 1) - s ^ (n + 1) := by
  have h1 : (1 / 2 : ℝ) ^ n ≤ s ^ n := pow_le_pow_left₀ (by norm_num) hs n
  have h2 : s ^ n ≤ t ^ n := pow_le_pow_left₀ (by linarith) hst n
  have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hst)
  have h4 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ t by linarith)
  rw [pow_succ, pow_succ]
  linarith

private lemma root_diff {θ a s t : ℝ} (hs : s ^ 2 = θ - a) (ht : t ^ 2 = θ - a / 2)
    (hst : s ≤ t) (ht1 : t ≤ 1) : a / 4 ≤ t - s := by
  nlinarith [mul_nonneg (sub_nonneg.2 hst) (show (0 : ℝ) ≤ 2 - s - t by linarith)]

/-- The inequality in the shell. Here `J` is `(2π)² ⟪ξ, K⟫`. -/
private lemma shell_alg {p k θ a J : ℝ} (hp : 0 ≤ p) (hk : 0 < k) (hak : a ≤ k / 4)
    (ha1 : a ≤ 1 / 4) (hθ : 1 / 2 ≤ θ) (h : θ - a < p ^ 2) (hJ : p * k / 2 ≤ J) :
    a ≤ p ^ 2 + 2 * J + k ^ 2 - θ := by
  have hp2 : 1 / 2 ≤ p := by
    by_contra hc
    have hc' := not_le.1 hc
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hp2 hk.le, sq_nonneg k]

private lemma min_alg {k : ℝ} (hk : 0 < k) :
    ∃ a : ℝ, 0 < a ∧ a ≤ k / 4 ∧ a ≤ 1 / 4 ∧ min (k ^ 2) 1 ≤ 16 * a ^ 2 := by
  rcases le_total k 1 with h | h
  · refine ⟨k / 4, by linarith, le_rfl, by linarith, (min_le_left _ _).trans ?_⟩
    exact le_of_eq (by ring)
  · refine ⟨1 / 4, by norm_num, by linarith, le_rfl, (min_le_right _ _).trans ?_⟩
    norm_num

private lemma final_alg {a m v w L x : ℝ} (ha : 0 < a) (hw : 0 < w) (hm : 0 < m)
    (hx : x ≤ 16 * a ^ 2) (hv : w * (a / 4) * m ≤ v) (hL : a / 2 * v ≤ L) :
    w * m / 128 * x ≤ L := by
  have h1 := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ w * m / 128 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hv (show (0 : ℝ) ≤ a / 2 by positivity)
  calc w * m / 128 * x ≤ w * m / 128 * (16 * a ^ 2) := h1
    _ = a / 2 * (w * (a / 4) * m) := by ring
    _ ≤ a / 2 * v := h2
    _ ≤ L := hL

private lemma measurableSet_region (θ : ℝ) (K : E d) :
    MeasurableSet {ξ : E d | kin ξ < θ ∧ θ < kin (ξ + K)} := by
  have h : {ξ : E d | kin ξ < θ ∧ θ < kin (ξ + K)}
      = {ξ : E d | kin ξ < θ} ∩ {ξ : E d | θ < kin (ξ + K)} := by
    ext ξ
    exact Iff.rfl
  rw [h]
  exact ((isOpen_lt continuous_kin continuous_const).inter
    (isOpen_lt continuous_const (continuous_kin_add K))).measurableSet

private lemma kin_nonneg (ξ : E d) : 0 ≤ kin ξ := by
  unfold kin
  exact sq_nonneg _

private lemma region_lt_top {θ : ℝ} (hθ : θ ≤ 1) (K : E d) :
    volume {ξ : E d | kin ξ < θ ∧ θ < kin (ξ + K)} < ⊤ := by
  have hsub : {ξ : E d | kin ξ < θ ∧ θ < kin (ξ + K)} ⊆ Metric.closedBall (0 : E d) 1 := by
    intro ξ hξ
    have h1 : kin ξ < θ := hξ.1
    rw [mem_closedBall_zero_iff]
    apply norm_le_of_two_pi (norm_nonneg ξ)
    unfold kin at h1
    by_contra hc
    have hc' := not_le.1 hc
    nlinarith
  exact measure_lt_top_of_subset hsub measure_closedBall_lt_top.ne

private lemma integrable_kernel {θ : ℝ} (hθ : θ ≤ 1) (K : E d) :
    Integrable (fun ξ : E d => {ξ : E d | kin ξ < θ ∧ θ < kin (ξ + K)}.indicator
      (fun ξ => min (θ - kin ξ) (kin (ξ + K) - θ)) ξ) volume := by
  have hc : Continuous (fun ξ : E d => min (θ - kin ξ) (kin (ξ + K) - θ)) := by
    unfold kin
    fun_prop
  have hb : ∀ ξ ∈ {ξ : E d | kin ξ < θ ∧ θ < kin (ξ + K)},
      ‖min (θ - kin ξ) (kin (ξ + K) - θ)‖ ≤ θ := by
    intro ξ hξ
    have h1 : kin ξ < θ := hξ.1
    have h2 : θ < kin (ξ + K) := hξ.2
    rw [Real.norm_of_nonneg (le_min (sub_nonneg.2 h1.le) (sub_nonneg.2 h2.le))]
    have h3 := kin_nonneg ξ
    exact (min_le_left _ _).trans (by linarith)
  have hon : IntegrableOn (fun ξ : E d => min (θ - kin ξ) (kin (ξ + K) - θ))
      {ξ : E d | kin ξ < θ ∧ θ < kin (ξ + K)} volume :=
    IntegrableOn.of_bound (region_lt_top hθ K) hc.aestronglyMeasurable θ
      (ae_restrict_of_forall_mem (measurableSet_region θ K) hb)
  exact hon.integrable_indicator (measurableSet_region θ K)

private lemma kernel_nonneg (θ : ℝ) (K ξ : E d) :
    0 ≤ {ξ : E d | kin ξ < θ ∧ θ < kin (ξ + K)}.indicator
      (fun ξ => min (θ - kin ξ) (kin (ξ + K) - θ)) ξ := by
  apply Set.indicator_nonneg
  intro η hη
  have h1 : kin η < θ := hη.1
  have h2 : θ < kin (η + K) := hη.2
  exact le_min (sub_nonneg.2 h1.le) (sub_nonneg.2 h2.le)

private lemma kernel_ge {θ a s t : ℝ} {K ξ : E d} (hK : K ≠ 0) (ha : 0 < a)
    (hak : a ≤ 2 * Real.pi * ‖K‖ / 4) (ha1 : a ≤ 1 / 4) (hθ : 1 / 2 ≤ θ)
    (hs0 : 0 ≤ s) (hs : s ^ 2 = θ - a) (ht : t ^ 2 = θ - a / 2)
    (h2 : ξ ∈ cone K t) (h1 : ξ ∉ cone K s) :
    a / 2 ≤ {ξ : E d | kin ξ < θ ∧ θ < kin (ξ + K)}.indicator
      (fun ξ => min (θ - kin ξ) (kin (ξ + K) - θ)) ξ := by
  have hpi := Real.pi_pos
  have hk : 0 < 2 * Real.pi * ‖K‖ := mul_pos (by linarith) (norm_pos_iff.2 hK)
  have hp : 0 ≤ 2 * Real.pi * ‖ξ‖ := mul_nonneg (by linarith) (norm_nonneg ξ)
  obtain ⟨hc, hpt⟩ := (mem_cone K t ξ).1 h2
  have hps : s < 2 * Real.pi * ‖ξ‖ := by
    by_contra hcon
    exact h1 ((mem_cone K s ξ).2 ⟨hc, not_lt.1 hcon⟩)
  have hlo : θ - a < (2 * Real.pi * ‖ξ‖) ^ 2 := by nlinarith
  have hhi : (2 * Real.pi * ‖ξ‖) ^ 2 ≤ θ - a / 2 := by nlinarith
  have hJ : 2 * Real.pi * ‖ξ‖ * (2 * Real.pi * ‖K‖) / 2 ≤ (2 * Real.pi) ^ 2 * inner ℝ ξ K := by
    have h3 := mul_le_mul_of_nonneg_left hc (sq_nonneg (2 * Real.pi))
    calc 2 * Real.pi * ‖ξ‖ * (2 * Real.pi * ‖K‖) / 2
        = (2 * Real.pi) ^ 2 * (‖ξ‖ * ‖K‖ / 2) := by ring
      _ ≤ _ := h3
  have hmain := shell_alg hp hk hak ha1 hθ hlo hJ
  have hka : kin (ξ + K) = (2 * Real.pi * ‖ξ‖) ^ 2 + 2 * ((2 * Real.pi) ^ 2 * inner ℝ ξ K)
      + (2 * Real.pi * ‖K‖) ^ 2 := kin_add ξ K
  have hk1 : kin ξ ≤ θ - a / 2 := hhi
  have hk2 : a ≤ kin (ξ + K) - θ := by rw [hka]; exact hmain
  have hmem : ξ ∈ {ξ : E d | kin ξ < θ ∧ θ < kin (ξ + K)} :=
    ⟨show kin ξ < θ by linarith, show θ < kin (ξ + K) by linarith⟩
  rw [Set.indicator_of_mem hmem]
  exact le_min (by linarith) (by linarith)

private lemma surfKernel_nonneg (θ : ℝ) (K : E d) : 0 ≤ surfKernel d θ K := by
  unfold surfKernel
  exact integral_nonneg (fun ξ => kernel_nonneg θ K ξ)

private lemma surfKernel_ge_shell {θ a s t : ℝ} {K : E d} (hK : K ≠ 0) (ha : 0 < a)
    (hak : a ≤ 2 * Real.pi * ‖K‖ / 4) (ha1 : a ≤ 1 / 4) (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1)
    (hs0 : 0 ≤ s) (hs : s ^ 2 = θ - a) (ht : t ^ 2 = θ - a / 2) :
    a / 2 * volume.real (cone K t \ cone K s) ≤ surfKernel d θ K := by
  have hA : MeasurableSet (cone K t \ cone K s) :=
    (measurableSet_cone K t).diff (measurableSet_cone K s)
  have hAt : volume (cone K t \ cone K s) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ h => h.1) (cone_ne_top K t)
  have hint := integrable_kernel hθ1 K
  have h1 := setIntegral_ge_of_const_le_real (μ := volume) hA hAt
    (fun ξ hξ => kernel_ge hK ha hak ha1 hθ hs0 hs ht hξ.1 hξ.2) hint.integrableOn
  have h2 := setIntegral_le_integral (s := cone K t \ cone K s) hint
    (ae_of_all _ (fun ξ => kernel_nonneg θ K ξ))
  unfold surfKernel
  exact h1.trans h2

private lemma shell_vol (n : ℕ) {s t : ℝ} (K : E (n + 1)) (hK : K ≠ 0) (hs : 1 / 2 ≤ s)
    (hst : s ≤ t) :
    (1 / 2 : ℝ) ^ n * (t - s) * volume.real (Metric.ball (0 : E (n + 1)) (1 / (8 * Real.pi)))
      ≤ volume.real (cone K t \ cone K s) := by
  have hs0 : 0 < s := by linarith
  have hsub : cone K s ⊆ cone K t := by
    intro ξ hξ
    have h := (mem_cone K s ξ).1 hξ
    exact (mem_cone K t ξ).2 ⟨h.1, h.2.trans hst⟩
  rw [measureReal_sdiff hsub (measurableSet_cone K s) (cone_ne_top K t),
    cone_vol K hs0, cone_vol K (hs0.trans_le hst), ← sub_mul]
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n * (t - s) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hst)
  exact mul_le_mul (pow_diff n hs hst) (cone_one_ge K hK) measureReal_nonneg
    (h0.trans (pow_diff n hs hst))

theorem surfKernel_lower (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ ∈ Icc (1 / 2 : ℝ) 1, ∀ K : E d, c * min (kin K) 1 ≤ surfKernel d θ K := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hm : 0 < volume.real (Metric.ball (0 : E (n + 1)) (1 / (8 * Real.pi))) := by
    have hr : 0 < 1 / (8 * Real.pi) := by
      have := Real.pi_pos
      positivity
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  have hw : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  refine ⟨(1 / 2 : ℝ) ^ n * volume.real (Metric.ball (0 : E (n + 1)) (1 / (8 * Real.pi))) / 128,
    div_pos (mul_pos hw hm) (by norm_num), ?_⟩
  intro θ hθ K
  have hθ0 : 1 / 2 ≤ θ := hθ.1
  have hθ1 : θ ≤ 1 := hθ.2
  by_cases hK : K = 0
  · have h0 : kin K = 0 := by
      rw [hK]
      simp [kin, norm_zero]
    rw [h0, min_eq_left zero_le_one, mul_zero]
    exact surfKernel_nonneg θ K
  · have hk : 0 < 2 * Real.pi * ‖K‖ :=
      mul_pos (by have := Real.pi_pos; linarith) (norm_pos_iff.2 hK)
    obtain ⟨a, ha, hak, ha1, hmin⟩ := min_alg hk
    have hs : √(θ - a) ^ 2 = θ - a := Real.sq_sqrt (by linarith)
    have ht : √(θ - a / 2) ^ 2 = θ - a / 2 := Real.sq_sqrt (by linarith)
    have hs0 : 0 ≤ √(θ - a) := Real.sqrt_nonneg _
    have ht0 : 0 ≤ √(θ - a / 2) := Real.sqrt_nonneg _
    have hst : √(θ - a) ≤ √(θ - a / 2) := Real.sqrt_le_sqrt (by linarith)
    generalize √(θ - a) = s at hs hs0 hst
    generalize √(θ - a / 2) = t at ht ht0 hst
    have hs2 : 1 / 2 ≤ s := by
      by_contra hc
      have hc' := not_le.1 hc
      nlinarith
    have ht1 : t ≤ 1 := by
      by_contra hc
      have hc' := not_le.1 hc
      nlinarith
    have hv := shell_vol n K hK hs2 hst
    have hL := surfKernel_ge_shell hK ha hak ha1 hθ0 hθ1 hs0 hs ht
    have hv' : (1 / 2 : ℝ) ^ n * (a / 4)
        * volume.real (Metric.ball (0 : E (n + 1)) (1 / (8 * Real.pi)))
        ≤ volume.real (cone K t \ cone K s) :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (root_diff hs ht hst ht1) hw.le) hm.le).trans hv
    exact final_alg ha hw hm hmin hv' hL

end OptimalBalls

end
