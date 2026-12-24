-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Local

/-! # The multiplier estimate (2.9) of the paper -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

private lemma kin_nonneg (ξ : E d) : 0 ≤ kin ξ := sq_nonneg _

private lemma continuous_kin : Continuous (kin (d := d)) := by
  unfold kin
  exact (continuous_const.mul continuous_norm).pow 2

private lemma continuous_gPlus (θ : ℝ) : Continuous (gPlus θ (d := d)) := by
  unfold gPlus
  exact Real.continuous_sqrt.comp ((continuous_kin.sub continuous_const).max continuous_const)

private lemma continuous_gMinus (θ : ℝ) : Continuous (gMinus θ (d := d)) := by
  unfold gMinus
  exact Real.continuous_sqrt.comp ((continuous_const.sub continuous_kin).max continuous_const)

private lemma volume_real_closedBall (x : E d) (r : ℝ) (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = r ^ d * volume.real (Metric.closedBall (0 : E d) 1) := by
  change (volume (Metric.closedBall x r)).toReal =
    r ^ d * (volume (Metric.closedBall (0 : E d) 1)).toReal
  rw [Measure.addHaar_closedBall volume x hr,
    Measure.addHaar_closedBall volume (0 : E d) (zero_le_one : (0 : ℝ) ≤ 1)]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d)]

private lemma kin_le_iff_mem_closedBall {s : ℝ} (hs : 0 ≤ s) (ξ : E d) :
    kin ξ ≤ s ↔ ξ ∈ Metric.closedBall (0 : E d) (Real.sqrt s / (2 * Real.pi)) := by
  have hp0 : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hp0, mul_comm ‖ξ‖]
  constructor
  · intro h
    have h1 : Real.sqrt (kin ξ) ≤ Real.sqrt s := Real.sqrt_le_sqrt h
    rwa [kin, Real.sqrt_sq (by positivity)] at h1
  · intro h
    have hnn : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
    calc kin ξ = (2 * Real.pi * ‖ξ‖) ^ 2 := rfl
      _ ≤ (Real.sqrt s) ^ 2 := by nlinarith [Real.sqrt_nonneg s]
      _ = s := Real.sq_sqrt hs

private lemma mem_closedBall_imp_kin_lt {s r : ℝ} (hs : 0 ≤ s)
    (hr_lt : r < Real.sqrt s / (2 * Real.pi)) {ξ : E d}
    (hξ : ξ ∈ Metric.closedBall (0 : E d) r) :
    kin ξ < s := by
  have hp0 : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Metric.mem_closedBall, dist_zero_right] at hξ
  have h1 : 2 * Real.pi * ‖ξ‖ < Real.sqrt s := by
    have h2 : ‖ξ‖ < Real.sqrt s / (2 * Real.pi) := lt_of_le_of_lt hξ hr_lt
    rw [lt_div_iff₀ hp0] at h2
    linarith
  have hnn : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
  calc kin ξ = (2 * Real.pi * ‖ξ‖) ^ 2 := rfl
    _ < (Real.sqrt s) ^ 2 := by nlinarith [Real.sqrt_nonneg s]
    _ = s := Real.sq_sqrt hs

private lemma kin_le_16_eq_closedBall :
    {ξ : E d | kin ξ ≤ 16} = Metric.closedBall (0 : E d) (4 / (2 * Real.pi)) := by
  ext ξ
  have hsq16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [hsq16] using kin_le_iff_mem_closedBall (d := d) (by norm_num : (0 : ℝ) ≤ 16) ξ

private lemma pow_sub_pow_le_sq_sub_sq {n : ℕ} (hn : 2 ≤ n) {a b R : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbR : b ≤ R) :
    b ^ n - a ^ n ≤ (n : ℝ) * R ^ (n - 2) * (b ^ 2 - a ^ 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_ofNat, Nat.sub_self, pow_zero, mul_one]
    nlinarith
  | succ k hk ih =>
    have hR : 0 ≤ R := ha.trans (hab.trans hbR)
    have hbk : 0 ≤ b ^ k - a ^ k := sub_nonneg.mpr (pow_le_pow_left₀ ha hab k)
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    have hks : k = (k - 1) + 1 := by omega
    have hsplit : b ^ (k + 1) - a ^ (k + 1) =
        b * (b ^ k - a ^ k) + a ^ (k - 1) * (a * (b - a)) := by
      have hak : a ^ k = a ^ (k - 1) * a := by
        conv_lhs => rw [hks]
        rw [pow_succ]
      rw [pow_succ', pow_succ', hak]
      ring
    have hterm1 : b * (b ^ k - a ^ k) ≤ (k : ℝ) * R ^ (k - 1) * (b ^ 2 - a ^ 2) := by
      have h1 : b * (b ^ k - a ^ k) ≤ R * ((k : ℝ) * R ^ (k - 2) * (b ^ 2 - a ^ 2)) :=
        mul_le_mul hbR ih hbk hR
      have h2 : R * ((k : ℝ) * R ^ (k - 2) * (b ^ 2 - a ^ 2)) =
          (k : ℝ) * R ^ (k - 1) * (b ^ 2 - a ^ 2) := by
        rw [hk1, pow_succ']
        ring
      linarith
    have hterm2 : a ^ (k - 1) * (a * (b - a)) ≤ R ^ (k - 1) * (b ^ 2 - a ^ 2) :=
      mul_le_mul (pow_le_pow_left₀ ha (hab.trans hbR) _) (by nlinarith) (by nlinarith)
        (pow_nonneg hR _)
    have hsub : k + 1 - 2 = k - 1 := by omega
    rw [hsplit, hsub]
    push_cast
    linarith

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rw [abs_le]
  constructor
  · have h1 : y ≤ |x - y| + max x 0 := by linarith [le_max_left x 0, neg_le_abs (x - y)]
    have h2 : 0 ≤ |x - y| + max x 0 := by linarith [le_max_right x 0, abs_nonneg (x - y)]
    linarith [max_le h1 h2]
  · have h1 : x ≤ |x - y| + max y 0 := by linarith [le_max_left y 0, le_abs_self (x - y)]
    have h2 : 0 ≤ |x - y| + max y 0 := by linarith [le_max_right y 0, abs_nonneg (x - y)]
    linarith [max_le h1 h2]

private lemma sqrt_posPart_sub_sq_le (x y : ℝ) :
    (Real.sqrt (max x 0) - Real.sqrt (max y 0)) ^ 2 ≤ |x - y| := by
  set a := Real.sqrt (max x 0)
  set b := Real.sqrt (max y 0)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = max x 0 := Real.sq_sqrt (le_max_right x 0)
  have hb2 : b ^ 2 = max y 0 := Real.sq_sqrt (le_max_right y 0)
  have hab : (a - b) ^ 2 ≤ |a ^ 2 - b ^ 2| := by
    refine le_abs.mpr ?_
    rcases le_total b a with h | h
    · left; nlinarith
    · right; nlinarith
  calc (a - b) ^ 2 ≤ |a ^ 2 - b ^ 2| := hab
    _ = |max x 0 - max y 0| := by rw [ha2, hb2]
    _ ≤ |x - y| := abs_max_zero_sub_le x y

private lemma sqrt_posPart_sub_sq_mul_abs_le (x y : ℝ) :
    (Real.sqrt (max x 0) - Real.sqrt (max y 0)) ^ 2 * |y| ≤ |x - y| ^ 2 := by
  set a := Real.sqrt (max x 0)
  set b := Real.sqrt (max y 0)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = max x 0 := Real.sq_sqrt (le_max_right x 0)
  have hb2 : b ^ 2 = max y 0 := Real.sq_sqrt (le_max_right y 0)
  rcases lt_or_ge 0 y with hy | hy
  · have hby : b ^ 2 = y := by rw [hb2, max_eq_left hy.le]
    have h1 : |y| ≤ (a + b) ^ 2 := by
      rw [abs_of_pos hy]
      nlinarith
    have h2 : (a - b) ^ 2 * |y| ≤ (a ^ 2 - b ^ 2) ^ 2 := by
      calc (a - b) ^ 2 * |y| ≤ (a - b) ^ 2 * (a + b) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (a ^ 2 - b ^ 2) ^ 2 := by ring
    calc (a - b) ^ 2 * |y| ≤ (a ^ 2 - b ^ 2) ^ 2 := h2
      _ = |max x 0 - max y 0| ^ 2 := by rw [ha2, hb2, sq_abs]
      _ ≤ |x - y| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_max_zero_sub_le x y) 2
  · have hb0 : b = 0 := by
      change Real.sqrt (max y 0) = 0
      rw [max_eq_right hy, Real.sqrt_zero]
    rw [hb0, sub_zero, ha2, abs_of_nonpos hy, sq_abs]
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, zero_mul]
      exact sq_nonneg _
    · rw [max_eq_left hx]
      nlinarith

private lemma abs_kin_add_sub_le (ξ q : E d) :
    |kin (ξ + q) - kin ξ| ≤
      2 * (2 * Real.pi * ‖ξ‖) * (2 * Real.pi * ‖q‖) + (2 * Real.pi * ‖q‖) ^ 2 := by
  have h1 : ‖ξ + q‖ ≤ ‖ξ‖ + ‖q‖ := norm_add_le ξ q
  have h2 : ‖ξ‖ ≤ ‖ξ + q‖ + ‖q‖ := by
    simpa using norm_add_le (ξ + q) (-q)
  have hdiff : |‖ξ + q‖ - ‖ξ‖| ≤ ‖q‖ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : ‖ξ + q‖ + ‖ξ‖ ≤ 2 * ‖ξ‖ + ‖q‖ := by linarith
  have hnorm_sq : |‖ξ + q‖ ^ 2 - ‖ξ‖ ^ 2| ≤ 2 * ‖ξ‖ * ‖q‖ + ‖q‖ ^ 2 := by
    calc |‖ξ + q‖ ^ 2 - ‖ξ‖ ^ 2|
        = |‖ξ + q‖ - ‖ξ‖| * |‖ξ + q‖ + ‖ξ‖| := by rw [sq_sub_sq, abs_mul, mul_comm]
      _ = |‖ξ + q‖ - ‖ξ‖| * (‖ξ + q‖ + ‖ξ‖) := by
          rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      _ ≤ ‖q‖ * (2 * ‖ξ‖ + ‖q‖) :=
          mul_le_mul hdiff hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg q)
      _ = 2 * ‖ξ‖ * ‖q‖ + ‖q‖ ^ 2 := by ring
  have hkin_eq : kin (ξ + q) - kin ξ = (2 * Real.pi) ^ 2 * (‖ξ + q‖ ^ 2 - ‖ξ‖ ^ 2) := by
    unfold kin; ring
  calc |kin (ξ + q) - kin ξ|
      = (2 * Real.pi) ^ 2 * |‖ξ + q‖ ^ 2 - ‖ξ‖ ^ 2| := by
        rw [hkin_eq, abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ (2 * Real.pi) ^ 2 * (2 * ‖ξ‖ * ‖q‖ + ‖q‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg _)
    _ = 2 * (2 * Real.pi * ‖ξ‖) * (2 * Real.pi * ‖q‖) + (2 * Real.pi * ‖q‖) ^ 2 := by ring

private lemma exists_dyadic_band {b0 t : ℝ} (hb0 : 0 < b0) (ht_lo : b0 < t) :
    ∀ J : ℕ, t ≤ (2 : ℝ) ^ J * b0 →
      ∃ j < J, (2 : ℝ) ^ j * b0 < t ∧ t ≤ (2 : ℝ) ^ (j + 1) * b0
  | 0, h => by simp at h; linarith
  | J + 1, h => by
      by_cases hmid : t ≤ (2 : ℝ) ^ J * b0
      · obtain ⟨j, hj, h1, h2⟩ := exists_dyadic_band hb0 ht_lo J hmid
        exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      · exact ⟨J, Nat.lt_succ_self J, lt_of_not_ge hmid, h⟩

private lemma integrable_indicator_const {s : Set (E d)} (hs : MeasurableSet s)
    (hfin : volume s < ⊤) (c : ℝ) : Integrable (s.indicator (fun _ => c)) := by
  rw [integrable_indicator_iff hs]
  haveI : IsFiniteMeasure (volume.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  exact integrable_const c

private lemma integral_sum_range_indicator {J : ℕ} (A : ℕ → Set (E d)) (c : ℕ → ℝ)
    (hmeas : ∀ j, MeasurableSet (A j)) (hfin : ∀ j, volume (A j) < ⊤) :
    Integrable (fun ξ => ∑ j ∈ Finset.range J, (A j).indicator (fun _ => c j) ξ) ∧
    ∫ ξ, (∑ j ∈ Finset.range J, (A j).indicator (fun _ => c j) ξ) =
      ∑ j ∈ Finset.range J, volume.real (A j) * c j := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hj_int : Integrable ((A J).indicator (fun _ => c J)) :=
      integrable_indicator_const (hmeas J) (hfin J) (c J)
    have hsum : (fun ξ => ∑ j ∈ Finset.range (J + 1), (A j).indicator (fun _ => c j) ξ) =
        fun ξ => (∑ j ∈ Finset.range J, (A j).indicator (fun _ => c j) ξ) +
          (A J).indicator (fun _ => c J) ξ := by
      ext ξ
      exact Finset.sum_range_succ _ J
    rw [hsum]
    refine ⟨ih.1.add hj_int, ?_⟩
    rw [integral_add ih.1 hj_int, ih.2, integral_indicator (hmeas J), setIntegral_const,
      smul_eq_mul, Finset.sum_range_succ]

theorem qWeight_nonneg (q : E d) : 0 ≤ qWeight q := by
  unfold qWeight
  by_cases hq : ‖q‖ = 0
  · simp [kin, hq]
  · have hnorm : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq)
    have hm_pos : 0 < min (2 * Real.pi * ‖q‖) 1 := lt_min (by positivity) zero_lt_one
    have hm_le : min (2 * Real.pi * ‖q‖) 1 ≤ 1 := min_le_right _ _
    have hlog : 0 ≤ Real.log (1 / min (2 * Real.pi * ‖q‖) 1) :=
      Real.log_nonneg ((one_le_div hm_pos).mpr hm_le)
    have hkin : 0 ≤ kin q := kin_nonneg q
    exact mul_nonneg (le_min hkin zero_le_one) (by linarith)

theorem shell_volume_le (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ δ : ℝ, 0 ≤ δ →
    volume.real {ξ : E d | kin ξ ≤ 16 ∧ |kin ξ - θ| ≤ δ} ≤ C * δ := by
  set p0 : ℝ := 2 * Real.pi
  have hp0 : 0 < p0 := by positivity
  set c : ℝ := volume.real (Metric.closedBall (0 : E d) 1)
  have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
  refine ⟨1 + (d : ℝ) * (4 / p0) ^ (d - 2) * (2 / p0 ^ 2) * c, by positivity, ?_⟩
  intro θ hθ δ hδ
  set S : Set (E d) := {ξ : E d | kin ξ ≤ 16 ∧ |kin ξ - θ| ≤ δ}
  set s2 : ℝ := min (θ + δ) 16
  set s1 : ℝ := max (θ - δ) 0
  have hs1_nn : 0 ≤ s1 := le_max_right _ _
  have hs1_le_s2 : s1 ≤ s2 := by
    refine max_le ?_ ?_
    · exact le_min (by linarith) (by linarith [hθ.2])
    · exact le_min (by linarith [hθ.1]) (by norm_num)
  have hs2_nn : 0 ≤ s2 := hs1_nn.trans hs1_le_s2
  have hs2_le16 : s2 ≤ 16 := min_le_right _ _
  have hs_diff : s2 - s1 ≤ 2 * δ := by
    linarith [min_le_left (θ + δ) 16, le_max_left (θ - δ) 0]
  set R2 : ℝ := Real.sqrt s2 / p0
  set R1 : ℝ := Real.sqrt s1 / p0
  have hR1_nn : 0 ≤ R1 := div_nonneg (Real.sqrt_nonneg _) hp0.le
  have hR12 : R1 ≤ R2 := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hs1_le_s2) hp0.le
  have hR2_nn : 0 ≤ R2 := hR1_nn.trans hR12
  have hR2_le : R2 ≤ 4 / p0 := by
    have hsq16 : Real.sqrt s2 ≤ 4 := by
      calc Real.sqrt s2 ≤ Real.sqrt 16 := Real.sqrt_le_sqrt hs2_le16
        _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact div_le_div_of_nonneg_right hsq16 hp0.le
  have hS_sub : S ⊆ Metric.closedBall (0 : E d) R2 := by
    intro ξ hξ
    refine (kin_le_iff_mem_closedBall hs2_nn ξ).mp ?_
    exact le_min (by linarith [(abs_le.mp hξ.2).2]) hξ.1
  have hvol_bound : volume.real S ≤ (R2 ^ d - R1 ^ d) * c := by
    rcases eq_or_lt_of_le hR1_nn with hR1_zero | hR1_pos
    · rw [← hR1_zero, zero_pow (by omega : d ≠ 0), sub_zero, ← volume_real_closedBall 0 R2 hR2_nn]
      exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono hS_sub)
    · have hsub_r : ∀ r : ℝ, 0 ≤ r → r < R1 → volume.real S ≤ (R2 ^ d - r ^ d) * c := by
        intro r hr_nn hr_lt
        have hdisj : Disjoint S (Metric.closedBall (0 : E d) r) := by
          refine Set.disjoint_left.mpr ?_
          intro ξ hξS hξr
          have hlt : kin ξ < s1 := mem_closedBall_imp_kin_lt hs1_nn hr_lt hξr
          have hge : s1 ≤ kin ξ :=
            max_le (by linarith [(abs_le.mp hξS.2).1]) (kin_nonneg ξ)
          linarith
        have hunion_sub : S ∪ Metric.closedBall (0 : E d) r ⊆ Metric.closedBall (0 : E d) R2 :=
          Set.union_subset hS_sub (Metric.closedBall_subset_closedBall (hr_lt.le.trans hR12))
        have hsum : volume S + volume (Metric.closedBall (0 : E d) r) ≤
            volume (Metric.closedBall (0 : E d) R2) := by
          rw [← measure_union hdisj Metric.isClosed_closedBall.measurableSet]
          exact measure_mono hunion_sub
        have hfin2 : volume (Metric.closedBall (0 : E d) R2) ≠ ⊤ := measure_closedBall_lt_top.ne
        have hfinS : volume S ≠ ⊤ := ne_top_of_le_ne_top hfin2 (le_trans le_self_add hsum)
        have hfinr : volume (Metric.closedBall (0 : E d) r) ≠ ⊤ := measure_closedBall_lt_top.ne
        have hreal : volume.real S + volume.real (Metric.closedBall (0 : E d) r) ≤
            volume.real (Metric.closedBall (0 : E d) R2) := by
          change (volume S).toReal + (volume (Metric.closedBall (0 : E d) r)).toReal ≤
            (volume (Metric.closedBall (0 : E d) R2)).toReal
          rw [← ENNReal.toReal_add hfinS hfinr]
          exact ENNReal.toReal_mono hfin2 hsum
        rw [volume_real_closedBall 0 r hr_nn, volume_real_closedBall 0 R2 hR2_nn] at hreal
        linarith
      refine le_of_forall_pos_le_add ?_
      intro ε hε
      set M : ℝ := 2 * (d : ℝ) * R1 ^ (d - 1) * c + 1
      have hM_pos : 0 < M := by positivity
      set η : ℝ := min (R1 / 2) (ε / M)
      have hη_pos : 0 < η := lt_min (by linarith) (div_pos hε hM_pos)
      have hη_le1 : η ≤ R1 / 2 := min_le_left _ _
      have hη_le2 : η ≤ ε / M := min_le_right _ _
      set r : ℝ := R1 - η
      have hr_nn : 0 ≤ r := by linarith
      have hr_lt : r < R1 := by linarith
      have hdiff : R1 ^ d - r ^ d ≤ 2 * (d : ℝ) * R1 ^ (d - 1) * (R1 - r) := by
        have h1 := pow_sub_pow_le_sq_sub_sq hd hr_nn hr_lt.le le_rfl
        have h2 : R1 ^ 2 - r ^ 2 ≤ 2 * R1 * (R1 - r) := by nlinarith
        have h3 : (d : ℝ) * R1 ^ (d - 2) * (R1 ^ 2 - r ^ 2) ≤
            (d : ℝ) * R1 ^ (d - 2) * (2 * R1 * (R1 - r)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have hd1 : d - 1 = (d - 2) + 1 := by omega
        have h4 : (d : ℝ) * R1 ^ (d - 2) * (2 * R1 * (R1 - r)) =
            2 * (d : ℝ) * R1 ^ (d - 1) * (R1 - r) := by
          rw [hd1, pow_succ]
          ring
        linarith
      have hMη : M * η ≤ ε := by
        rw [mul_comm]
        exact (le_div_iff₀ hM_pos).mp hη_le2
      have htail : (R1 ^ d - r ^ d) * c ≤ ε := by
        have h1 : (R1 ^ d - r ^ d) * c ≤ 2 * (d : ℝ) * R1 ^ (d - 1) * η * c := by
          have := mul_le_mul_of_nonneg_right hdiff hc_nn
          simpa [r] using this
        nlinarith
      have hbase := hsub_r r hr_nn hr_lt
      linarith
  have hpow : R2 ^ d - R1 ^ d ≤ (d : ℝ) * (4 / p0) ^ (d - 2) * (R2 ^ 2 - R1 ^ 2) :=
    pow_sub_pow_le_sq_sub_sq hd hR1_nn hR12 hR2_le
  have hsq : R2 ^ 2 - R1 ^ 2 ≤ (2 / p0 ^ 2) * δ := by
    have hR2_sq : R2 ^ 2 = s2 / p0 ^ 2 := by rw [div_pow, Real.sq_sqrt hs2_nn]
    have hR1_sq : R1 ^ 2 = s1 / p0 ^ 2 := by rw [div_pow, Real.sq_sqrt hs1_nn]
    rw [hR2_sq, hR1_sq, ← sub_div, mul_comm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg p0)
  have hmul1 : R2 ^ d - R1 ^ d ≤ (d : ℝ) * (4 / p0) ^ (d - 2) * (2 / p0 ^ 2) * δ := by
    have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (d : ℝ) * (4 / p0) ^ (d - 2) by positivity)
    linarith
  have hmul2 : (R2 ^ d - R1 ^ d) * c ≤ (d : ℝ) * (4 / p0) ^ (d - 2) * (2 / p0 ^ 2) * c * δ := by
    have := mul_le_mul_of_nonneg_right hmul1 hc_nn
    linarith
  linarith

theorem multiplier_le {θ : ℝ} (ξ q : E d) :
    (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 ≤ |kin (ξ + q) - kin ξ| ∧
    (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 ≤ |kin (ξ + q) - kin ξ| ∧
    (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * |kin ξ - θ| ≤ |kin (ξ + q) - kin ξ| ^ 2 ∧
    (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 * |kin ξ - θ| ≤ |kin (ξ + q) - kin ξ| ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := sqrt_posPart_sub_sq_le (kin (ξ + q) - θ) (kin ξ - θ)
    simpa [gPlus, sub_sub_sub_cancel_right] using this
  · have := sqrt_posPart_sub_sq_le (θ - kin (ξ + q)) (θ - kin ξ)
    have hsub : (θ - kin (ξ + q)) - (θ - kin ξ) = -(kin (ξ + q) - kin ξ) := by ring
    rwa [hsub, abs_neg] at this
  · have := sqrt_posPart_sub_sq_mul_abs_le (kin (ξ + q) - θ) (kin ξ - θ)
    simpa [gPlus, sub_sub_sub_cancel_right] using this
  · have := sqrt_posPart_sub_sq_mul_abs_le (θ - kin (ξ + q)) (θ - kin ξ)
    have hsub : (θ - kin (ξ + q)) - (θ - kin ξ) = -(kin (ξ + q) - kin ξ) := by ring
    rwa [hsub, abs_neg, abs_sub_comm θ (kin ξ)] at this

private lemma main_ball_integral_le (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ q : E d,
      0 < 2 * Real.pi * ‖q‖ → 2 * Real.pi * ‖q‖ ≤ 1 →
      ∀ f : E d → ℝ, IntegrableOn f {ξ : E d | kin ξ ≤ 16} →
        (∀ ξ, kin ξ ≤ 16 → 0 ≤ f ξ) →
        (∀ ξ, kin ξ ≤ 16 → f ξ ≤ 9 * (2 * Real.pi * ‖q‖)) →
        (∀ ξ, kin ξ ≤ 16 → f ξ * |kin ξ - θ| ≤ (9 * (2 * Real.pi * ‖q‖)) ^ 2) →
        ∫ ξ in {ξ : E d | kin ξ ≤ 16}, f ξ ≤ C * qWeight q := by
  obtain ⟨C_sh, hC_sh_pos, hC_sh⟩ := shell_volume_le (d := d) hd
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c2 : ℝ := 1 / Real.log 2
  have hc2 : 0 < c2 := one_div_pos.mpr hlog2
  refine ⟨81 * (5 + 2 * c2) * C_sh, by positivity, ?_⟩
  intro θ hθ q hk_pos hk_le f hf_int hf_nn hf_b0 hf_b0_sq
  set k : ℝ := 2 * Real.pi * ‖q‖
  set b0 : ℝ := 9 * k
  have hb0_pos : 0 < b0 := by positivity
  set B : Set (E d) := {ξ : E d | kin ξ ≤ 16}
  have hB_eq : B = Metric.closedBall (0 : E d) (4 / (2 * Real.pi)) := kin_le_16_eq_closedBall
  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    exact Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := by
    rw [hB_eq]
    exact measure_closedBall_lt_top
  set x : ℝ := Real.log (16 / b0) / Real.log 2
  set J : ℕ := ⌈x⌉₊
  have h16_gt : 1 < 16 / b0 := (one_lt_div hb0_pos).mpr (by linarith)
  have hx_nn : 0 ≤ x := div_nonneg (Real.log_nonneg h16_gt.le) hlog2.le
  have h16_le_pow : 16 ≤ (2 : ℝ) ^ J * b0 := by
    have h1 : Real.log (16 / b0) ≤ Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog2).mp (Nat.le_ceil x)
    have h2 : 16 / b0 ≤ (2 : ℝ) ^ J := by
      have hexp := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
    exact (div_le_iff₀ hb0_pos).mp h2
  set A0 : Set (E d) := {ξ : E d | kin ξ ≤ 16 ∧ |kin ξ - θ| ≤ b0}
  set A : ℕ → Set (E d) := fun j =>
    {ξ : E d | kin ξ ≤ 16 ∧ (2 : ℝ) ^ j * b0 < |kin ξ - θ| ∧ |kin ξ - θ| ≤ (2 : ℝ) ^ (j + 1) * b0}
  have hA0_meas : MeasurableSet A0 :=
    hB_meas.inter (isClosed_le (continuous_abs.comp (continuous_kin.sub continuous_const))
      continuous_const).measurableSet
  have hA0_fin : volume A0 < ⊤ := lt_of_le_of_lt (measure_mono fun _ h => h.1) hB_fin
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j =>
    hB_meas.inter
      ((isOpen_lt continuous_const (continuous_abs.comp (continuous_kin.sub continuous_const))).measurableSet.inter
        (isClosed_le (continuous_abs.comp (continuous_kin.sub continuous_const))
          continuous_const).measurableSet)
  have hA_fin : ∀ j, volume (A j) < ⊤ := fun j =>
    lt_of_le_of_lt (measure_mono fun _ h => h.1) hB_fin
  set g : E d → ℝ := fun ξ =>
    A0.indicator (fun _ => b0) ξ + ∑ j ∈ Finset.range J, (A j).indicator (fun _ => b0 / (2 : ℝ) ^ j) ξ
  have hA0_int : Integrable (A0.indicator (fun _ => b0)) :=
    integrable_indicator_const hA0_meas hA0_fin b0
  have hsum_int_eq := integral_sum_range_indicator (J := J) A (fun j => b0 / (2 : ℝ) ^ j) hA_meas hA_fin
  have hg_int : Integrable g := hA0_int.add hsum_int_eq.1
  have h_le_g : ∀ ξ, B.indicator f ξ ≤ g ξ := by
    intro ξ
    have hA0_nn : 0 ≤ A0.indicator (fun _ => b0) ξ :=
      Set.indicator_nonneg (fun _ _ => hb0_pos.le) _
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range J, (A j).indicator (fun _ => b0 / (2 : ℝ) ^ j) ξ :=
      Finset.sum_nonneg (fun j _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
    by_cases hξ : ξ ∈ B
    · simp only [Set.indicator_of_mem hξ]
      have hξ_kin : kin ξ ≤ 16 := hξ
      by_cases hband : |kin ξ - θ| ≤ b0
      · have hmem : ξ ∈ A0 := ⟨hξ_kin, hband⟩
        have h1 : f ξ ≤ b0 := hf_b0 ξ hξ_kin
        have h2 : A0.indicator (fun _ => b0) ξ = b0 := by simp [hmem]
        change f ξ ≤ A0.indicator (fun _ => b0) ξ + _
        linarith
      · have ht_lo : b0 < |kin ξ - θ| := lt_of_not_ge hband
        have ht_le16 : |kin ξ - θ| ≤ 16 :=
          abs_le.mpr ⟨by linarith [kin_nonneg ξ, hθ.2], by linarith [hθ.1]⟩
        obtain ⟨j, hj_lt, hj_lo, hj_hi⟩ :=
          exists_dyadic_band hb0_pos ht_lo J (ht_le16.trans h16_le_pow)
        have hmem : ξ ∈ A j := ⟨hξ_kin, hj_lo, hj_hi⟩
        have hf_le : f ξ ≤ b0 / (2 : ℝ) ^ j := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : f ξ * ((2 : ℝ) ^ j * b0) ≤ b0 ^ 2 :=
            le_trans (mul_le_mul_of_nonneg_left hj_lo.le (hf_nn ξ hξ_kin)) (hf_b0_sq ξ hξ_kin)
          nlinarith
        have hterm : b0 / (2 : ℝ) ^ j ≤
            ∑ i ∈ Finset.range J, (A i).indicator (fun _ => b0 / (2 : ℝ) ^ i) ξ := by
          have := Finset.single_le_sum
            (f := fun i => (A i).indicator (fun _ => b0 / (2 : ℝ) ^ i) ξ)
            (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
            (Finset.mem_range.mpr hj_lt)
          simpa [hmem] using this
        change f ξ ≤ A0.indicator (fun _ => b0) ξ + _
        linarith
    · simp only [Set.indicator_of_notMem hξ]
      exact add_nonneg hA0_nn hsum_nn
  have hint_le : ∫ ξ in B, f ξ ≤ ∫ ξ, g ξ := by
    rw [← integral_indicator hB_meas]
    exact integral_mono ((integrable_indicator_iff hB_meas).mpr hf_int) hg_int h_le_g
  have hg_eq : ∫ ξ, g ξ =
      volume.real A0 * b0 + ∑ j ∈ Finset.range J, volume.real (A j) * (b0 / (2 : ℝ) ^ j) := by
    change ∫ ξ, (A0.indicator (fun _ => b0) ξ +
      ∑ j ∈ Finset.range J, (A j).indicator (fun _ => b0 / (2 : ℝ) ^ j) ξ) = _
    rw [integral_add hA0_int hsum_int_eq.1, integral_indicator hA0_meas, setIntegral_const,
      smul_eq_mul, hsum_int_eq.2]
  have hterm0 : volume.real A0 * b0 ≤ C_sh * b0 ^ 2 := by
    have := mul_le_mul_of_nonneg_right (hC_sh θ hθ b0 hb0_pos.le) hb0_pos.le
    linarith
  have htermj : ∀ j ∈ Finset.range J, volume.real (A j) * (b0 / (2 : ℝ) ^ j) ≤ 2 * C_sh * b0 ^ 2 := by
    intro j _
    set T : Set (E d) := {ξ : E d | kin ξ ≤ 16 ∧ |kin ξ - θ| ≤ (2 : ℝ) ^ (j + 1) * b0}
    have hT_ne : volume T ≠ ⊤ := ne_top_of_le_ne_top hB_fin.ne (measure_mono fun _ h => h.1)
    have hvol_le : volume.real (A j) ≤ C_sh * ((2 : ℝ) ^ (j + 1) * b0) :=
      le_trans (ENNReal.toReal_mono hT_ne (measure_mono fun _ h => ⟨h.1, h.2.2⟩))
        (hC_sh θ hθ ((2 : ℝ) ^ (j + 1) * b0) (by positivity))
    have hmul := mul_le_mul_of_nonneg_right hvol_le (show 0 ≤ b0 / (2 : ℝ) ^ j by positivity)
    have hsimp : C_sh * ((2 : ℝ) ^ (j + 1) * b0) * (b0 / (2 : ℝ) ^ j) = 2 * C_sh * b0 ^ 2 := by
      have h2j : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
    linarith
  have hsum_le : ∑ j ∈ Finset.range J, volume.real (A j) * (b0 / (2 : ℝ) ^ j) ≤
      (J : ℝ) * (2 * C_sh * b0 ^ 2) := by
    calc ∑ j ∈ Finset.range J, volume.real (A j) * (b0 / (2 : ℝ) ^ j)
        ≤ ∑ _j ∈ Finset.range J, (2 * C_sh * b0 ^ 2) := Finset.sum_le_sum htermj
      _ = (J : ℝ) * (2 * C_sh * b0 ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlogk_nn : 0 ≤ Real.log (1 / k) := Real.log_nonneg ((one_le_div hk_pos).mpr hk_le)
  have hJ_bound : 1 + 2 * (J : ℝ) ≤ (5 + 2 * c2) * (1 + Real.log (1 / k)) := by
    have hJ_le : (J : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_nn).le
    have h16_le : 16 / b0 ≤ 2 * (1 / k) := by
      rw [div_le_iff₀ hb0_pos]
      have : 2 * (1 / k) * b0 = 18 := by
        have hk0 : k ≠ 0 := hk_pos.ne'
        change 2 * (1 / k) * (9 * k) = 18
        field_simp
        ring
      linarith
    have hlog_le : Real.log (16 / b0) ≤ Real.log 2 + Real.log (1 / k) := by
      calc Real.log (16 / b0) ≤ Real.log (2 * (1 / k)) :=
            Real.log_le_log (by positivity) h16_le
        _ = Real.log 2 + Real.log (1 / k) := Real.log_mul (by norm_num) (by positivity)
    have hx_le : x ≤ 1 + c2 * Real.log (1 / k) := by
      have h1 : x ≤ (Real.log 2 + Real.log (1 / k)) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_le hlog2.le
      have h2 : (Real.log 2 + Real.log (1 / k)) / Real.log 2 = 1 + c2 * Real.log (1 / k) := by
        rw [add_div, div_self hlog2.ne', one_div_mul_eq_div]
      linarith
    nlinarith
  have hqW : k ^ 2 * (1 + Real.log (1 / k)) ≤ qWeight q := by
    have hkin_q : kin q = k ^ 2 := rfl
    have hkin_le1 : kin q ≤ 1 := by rw [hkin_q]; nlinarith
    unfold qWeight
    rw [min_eq_left hkin_le1, min_eq_left hk_le, hkin_q]
    nlinarith [sq_nonneg k]
  calc ∫ ξ in B, f ξ
      ≤ ∫ ξ, g ξ := hint_le
    _ ≤ C_sh * b0 ^ 2 * (1 + 2 * (J : ℝ)) := by rw [hg_eq]; linarith
    _ ≤ C_sh * b0 ^ 2 * ((5 + 2 * c2) * (1 + Real.log (1 / k))) :=
        mul_le_mul_of_nonneg_left hJ_bound (by positivity)
    _ = 81 * (5 + 2 * c2) * C_sh * (k ^ 2 * (1 + Real.log (1 / k))) := by
        change C_sh * (9 * k) ^ 2 * ((5 + 2 * c2) * (1 + Real.log (1 / k))) = _
        ring
    _ ≤ 81 * (5 + 2 * c2) * C_sh * qWeight q :=
        mul_le_mul_of_nonneg_left hqW (by positivity)

theorem gMinus_multiplier (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ q : E d,
    Integrable (fun ξ : E d => (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2) ∧
    ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 ≤ C * qWeight q := by
  obtain ⟨C_main, hC_main_pos, hC_main⟩ := main_ball_integral_le (d := d) hd
  set r1 : ℝ := 1 / (2 * Real.pi)
  have hr1_nn : 0 ≤ r1 := by positivity
  set V1 : ℝ := volume.real (Metric.closedBall (0 : E d) r1)
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  set C : ℝ := max C_main (4 * V1 + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hC_main_pos (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro θ hθ q
  have hsupp : ∀ ξ : E d, gMinus θ ξ ≠ 0 → ξ ∈ Metric.closedBall (0 : E d) r1 := by
    intro ξ hne
    have hle1 : kin ξ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      apply hne
      unfold gMinus
      rw [max_eq_right (by linarith [hθ.2]), Real.sqrt_zero]
    simpa [r1, Real.sqrt_one] using (kin_le_iff_mem_closedBall zero_le_one ξ).mp hle1
  have hsupp_shift : ∀ ξ : E d, gMinus θ (ξ + q) ≠ 0 → ξ ∈ Metric.closedBall (-q) r1 := by
    intro ξ hne
    have hmem := hsupp (ξ + q) hne
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    exact hmem
  set f : E d → ℝ := fun ξ => (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2
  have hf_cont : Continuous f :=
    (((continuous_gMinus θ).comp (continuous_id.add continuous_const)).sub
      (continuous_gMinus θ)).pow 2
  have hf_cs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (-q) r1).union (isCompact_closedBall 0 r1)) ?_
    intro ξ hξ
    have hne : gMinus θ (ξ + q) - gMinus θ ξ ≠ 0 := by
      intro h0
      exact hξ (by simp [f, h0])
    by_cases h1 : gMinus θ (ξ + q) = 0
    · right
      exact hsupp ξ (by intro h2; exact hne (by rw [h1, h2, sub_self]))
    · left
      exact hsupp_shift ξ h1
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_cs
  refine ⟨hf_int, ?_⟩
  set k : ℝ := 2 * Real.pi * ‖q‖
  have hk_nn : 0 ≤ k := by positivity
  rcases eq_or_lt_of_le hk_nn with hk_zero | hk_pos
  · have hq0 : q = 0 := by
      have hnorm0 : ‖q‖ = 0 := by nlinarith [Real.pi_pos]
      exact norm_eq_zero.mp hnorm0
    have hf0 : f = 0 := by ext ξ; simp [f, hq0]
    rw [show (∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2) = ∫ ξ, f ξ from rfl, hf0]
    simp only [Pi.zero_apply, integral_zero]
    exact mul_nonneg hC_pos.le (qWeight_nonneg q)
  · by_cases hk_le : k ≤ 1
    · set B : Set (E d) := {ξ : E d | kin ξ ≤ 16}
      have hB_eq : B = Metric.closedBall (0 : E d) (4 / (2 * Real.pi)) := kin_le_16_eq_closedBall
      have hB_meas : MeasurableSet B := by
        rw [hB_eq]
        exact Metric.isClosed_closedBall.measurableSet
      have hf_eq_ind : f = B.indicator f := by
        ext ξ
        by_cases hξ : ξ ∈ B
        · simp [hξ]
        · simp only [Set.indicator_of_notMem hξ]
          have hgt16 : 16 < kin ξ := lt_of_not_ge hξ
          have h0_xi : gMinus θ ξ = 0 := by
            unfold gMinus
            rw [max_eq_right (by linarith [hθ.2]), Real.sqrt_zero]
          have hp : 4 < 2 * Real.pi * ‖ξ‖ := by
            have hnn : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
            have hsq : (2 * Real.pi * ‖ξ‖) ^ 2 = kin ξ := rfl
            nlinarith
          have htri : ‖ξ‖ ≤ ‖ξ + q‖ + ‖q‖ := by
            simpa using norm_add_le (ξ + q) (-q)
          have hpq : 3 < 2 * Real.pi * ‖ξ + q‖ := by
            have : 2 * Real.pi * ‖ξ‖ ≤ 2 * Real.pi * ‖ξ + q‖ + k := by
              change 2 * Real.pi * ‖ξ‖ ≤ 2 * Real.pi * ‖ξ + q‖ + 2 * Real.pi * ‖q‖
              nlinarith [Real.pi_pos]
            linarith
          have hkin_pq : 1 < kin (ξ + q) := by
            change 1 < (2 * Real.pi * ‖ξ + q‖) ^ 2
            nlinarith
          have h0_pq : gMinus θ (ξ + q) = 0 := by
            unfold gMinus
            rw [max_eq_right (by linarith [hθ.2]), Real.sqrt_zero]
          simp [f, h0_xi, h0_pq]
      have hbound_diff : ∀ ξ : E d, kin ξ ≤ 16 → |kin (ξ + q) - kin ξ| ≤ 9 * k := by
        intro ξ hξ
        have hp_le : 2 * Real.pi * ‖ξ‖ ≤ 4 := by
          have hnn : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
          have hsq : (2 * Real.pi * ‖ξ‖) ^ 2 = kin ξ := rfl
          nlinarith
        have h1 := abs_kin_add_sub_le ξ q
        nlinarith
      have hmain := hC_main θ hθ q hk_pos hk_le f hf_int.integrableOn
        (fun ξ _ => sq_nonneg _)
        (fun ξ hξ => (multiplier_le (θ := θ) ξ q).2.1.trans (hbound_diff ξ hξ))
        (fun ξ hξ => (multiplier_le (θ := θ) ξ q).2.2.2.trans
          (pow_le_pow_left₀ (abs_nonneg _) (hbound_diff ξ hξ) 2))
      have hC_le : C_main * qWeight q ≤ C * qWeight q :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (qWeight_nonneg q)
      calc ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2
          = ∫ ξ, B.indicator f ξ := by rw [← hf_eq_ind]
        _ = ∫ ξ in B, f ξ := integral_indicator hB_meas
        _ ≤ C_main * qWeight q := hmain
        _ ≤ C * qWeight q := hC_le
    · have hk_gt : 1 < k := lt_of_not_ge hk_le
      have hqW_ge1 : 1 ≤ qWeight q := by
        have hkin_q : kin q = k ^ 2 := rfl
        have hkin_ge1 : 1 ≤ kin q := by rw [hkin_q]; nlinarith
        unfold qWeight
        rw [min_eq_right hkin_ge1, min_eq_right hk_gt.le, div_one, Real.log_one, hkin_q]
        nlinarith
      have h1_int : Integrable (fun ξ : E d => gMinus θ ξ ^ 2) := by
        refine ((continuous_gMinus θ).pow 2).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r1) ?_
        intro ξ hξ
        exact hsupp ξ (fun h0 => hξ (by simp [h0]))
      have h2_int : Integrable (fun ξ : E d => gMinus θ (ξ + q) ^ 2) := by
        refine (((continuous_gMinus θ).comp (continuous_id.add continuous_const)).pow 2).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (-q) r1) ?_
        intro ξ hξ
        exact hsupp_shift ξ (fun h0 => hξ (by simp [h0]))
      have h1_le : ∀ ξ : E d, gMinus θ ξ ^ 2 ≤ (Metric.closedBall (0 : E d) r1).indicator (fun _ => (1 : ℝ)) ξ := by
        intro ξ
        by_cases hξ : ξ ∈ Metric.closedBall (0 : E d) r1
        · simp only [Set.indicator_of_mem hξ]
          unfold gMinus
          rw [Real.sq_sqrt (le_max_right _ _)]
          exact max_le (by linarith [hθ.2, kin_nonneg ξ]) zero_le_one
        · simp only [Set.indicator_of_notMem hξ]
          have h0 : gMinus θ ξ = 0 := by
            by_contra hne
            exact hξ (hsupp ξ hne)
          simp [h0]
      have h2_le : ∀ ξ : E d, gMinus θ (ξ + q) ^ 2 ≤ (Metric.closedBall (-q) r1).indicator (fun _ => (1 : ℝ)) ξ := by
        intro ξ
        by_cases hξ : ξ ∈ Metric.closedBall (-q) r1
        · simp only [Set.indicator_of_mem hξ]
          unfold gMinus
          rw [Real.sq_sqrt (le_max_right _ _)]
          exact max_le (by linarith [hθ.2, kin_nonneg (ξ + q)]) zero_le_one
        · simp only [Set.indicator_of_notMem hξ]
          have h0 : gMinus θ (ξ + q) = 0 := by
            by_contra hne
            exact hξ (hsupp_shift ξ hne)
          simp [h0]
      have hint1 : ∫ ξ : E d, gMinus θ ξ ^ 2 ≤ V1 := by
        have hind_int := integrable_indicator_const
          (Metric.isClosed_closedBall (x := (0 : E d)) (ε := r1)).measurableSet
          measure_closedBall_lt_top (1 : ℝ)
        calc ∫ ξ : E d, gMinus θ ξ ^ 2
            ≤ ∫ ξ : E d, (Metric.closedBall (0 : E d) r1).indicator (fun _ => (1 : ℝ)) ξ :=
              integral_mono h1_int hind_int h1_le
          _ = V1 := by
              rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
                smul_eq_mul, mul_one]
      have hint2 : ∫ ξ : E d, gMinus θ (ξ + q) ^ 2 ≤ V1 := by
        have hind_int := integrable_indicator_const
          (Metric.isClosed_closedBall (x := -q) (ε := r1)).measurableSet
          measure_closedBall_lt_top (1 : ℝ)
        calc ∫ ξ : E d, gMinus θ (ξ + q) ^ 2
            ≤ ∫ ξ : E d, (Metric.closedBall (-q) r1).indicator (fun _ => (1 : ℝ)) ξ :=
              integral_mono h2_int hind_int h2_le
          _ = V1 := by
              rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
                smul_eq_mul, mul_one, volume_real_closedBall (-q) r1 hr1_nn,
                ← volume_real_closedBall (0 : E d) r1 hr1_nn]
      have hpw : ∀ ξ : E d, f ξ ≤ 2 * gMinus θ (ξ + q) ^ 2 + 2 * gMinus θ ξ ^ 2 := by
        intro ξ
        unfold f
        nlinarith [sq_nonneg (gMinus θ (ξ + q) + gMinus θ ξ)]
      have hdom_int : Integrable (fun ξ : E d => 2 * gMinus θ (ξ + q) ^ 2 + 2 * gMinus θ ξ ^ 2) :=
        (h2_int.const_mul 2).add (h1_int.const_mul 2)
      have hint_tot : ∫ ξ : E d, f ξ ≤ 4 * V1 := by
        calc ∫ ξ : E d, f ξ
            ≤ ∫ ξ : E d, (2 * gMinus θ (ξ + q) ^ 2 + 2 * gMinus θ ξ ^ 2) :=
              integral_mono hf_int hdom_int hpw
          _ = 2 * (∫ ξ : E d, gMinus θ (ξ + q) ^ 2) + 2 * (∫ ξ : E d, gMinus θ ξ ^ 2) := by
              rw [integral_add (h2_int.const_mul 2) (h1_int.const_mul 2),
                integral_const_mul, integral_const_mul]
          _ ≤ 4 * V1 := by linarith
      have h4V1_le : 4 * V1 ≤ C := by linarith [le_max_right C_main (4 * V1 + 1)]
      calc ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2
          ≤ 4 * V1 := hint_tot
        _ ≤ C * 1 := by linarith
        _ ≤ C * qWeight q := mul_le_mul_of_nonneg_left hqW_ge1 hC_pos.le

theorem gPlus_multiplier (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ q : E d, ∀ (M : E d → ℝ) (A : ℝ),
    (∀ ξ, 0 ≤ M ξ) → (∀ ξ, M ξ ≤ A) → Integrable (fun ξ => (1 + kin ξ) * M ξ) → ∫ ξ, (1 + kin ξ) * M ξ ≤ A →
    Integrable (fun ξ : E d => (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M ξ) ∧
    ∫ ξ : E d, (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M ξ ≤ C * A * qWeight q := by
  obtain ⟨C_main, hC_main_pos, hC_main⟩ := main_ball_integral_le (d := d) hd
  set C : ℝ := max (C_main + 10) 2
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro θ hθ q M A hM_nn hMA hInt hInt_le
  have hA_nn : 0 ≤ A := le_trans (hM_nn 0) (hMA 0)
  set k : ℝ := 2 * Real.pi * ‖q‖
  have hk_nn : 0 ≤ k := by positivity
  set h : E d → ℝ := fun ξ => (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2
  set f : E d → ℝ := fun ξ => h ξ * M ξ
  have hh_cont : Continuous h :=
    (((continuous_gPlus θ).comp (continuous_id.add continuous_const)).sub
      (continuous_gPlus θ)).pow 2
  have hdenom_pos : ∀ ξ : E d, 0 < 1 + kin ξ := fun ξ => by linarith [kin_nonneg ξ]
  have hcont_rat : Continuous (fun ξ : E d => h ξ / (1 + kin ξ)) :=
    hh_cont.div (continuous_const.add continuous_kin) (fun ξ => (hdenom_pos ξ).ne')
  have hf_eq : f = fun ξ : E d => (h ξ / (1 + kin ξ)) * ((1 + kin ξ) * M ξ) := by
    ext ξ
    change h ξ * M ξ = (h ξ / (1 + kin ξ)) * ((1 + kin ξ) * M ξ)
    rw [← mul_assoc, div_mul_cancel₀ _ (hdenom_pos ξ).ne']
  have hf_asm : AEStronglyMeasurable f volume := by
    rw [hf_eq]
    exact hcont_rat.aestronglyMeasurable.mul hInt.aestronglyMeasurable
  have hf_dom_bound : ∀ ξ : E d, ‖f ξ‖ ≤ (1 + 2 * k ^ 2) * ((1 + kin ξ) * M ξ) := by
    intro ξ
    have hf_nn : 0 ≤ f ξ := mul_nonneg (sq_nonneg _) (hM_nn ξ)
    rw [Real.norm_of_nonneg hf_nn]
    have h1 : h ξ ≤ 2 * (2 * Real.pi * ‖ξ‖) * k + k ^ 2 :=
      (multiplier_le (θ := θ) ξ q).1.trans (abs_kin_add_sub_le ξ q)
    have h2 : 2 * (2 * Real.pi * ‖ξ‖) * k + k ^ 2 ≤ (1 + 2 * k ^ 2) * (1 + kin ξ) := by
      have hsq : kin ξ = (2 * Real.pi * ‖ξ‖) ^ 2 := rfl
      have h_amgm : 2 * (2 * Real.pi * ‖ξ‖) * k ≤ kin ξ + k ^ 2 := by
        rw [hsq]
        nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖ - k)]
      nlinarith [kin_nonneg ξ, sq_nonneg k]
    have h3 : h ξ * M ξ ≤ ((1 + 2 * k ^ 2) * (1 + kin ξ)) * M ξ :=
      mul_le_mul_of_nonneg_right (h1.trans h2) (hM_nn ξ)
    simpa [f, mul_assoc] using h3
  have hf_int : Integrable f :=
    (hInt.const_mul (1 + 2 * k ^ 2)).mono' hf_asm (ae_of_all _ hf_dom_bound)
  refine ⟨hf_int, ?_⟩
  rcases eq_or_lt_of_le hk_nn with hk_zero | hk_pos
  · have hq0 : q = 0 := by
      have hnorm0 : ‖q‖ = 0 := by nlinarith [Real.pi_pos]
      exact norm_eq_zero.mp hnorm0
    have hf0 : f = 0 := by ext ξ; simp [f, h, hq0]
    rw [show (∫ ξ : E d, (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M ξ) = ∫ ξ, f ξ from rfl, hf0]
    simp only [Pi.zero_apply, integral_zero]
    exact mul_nonneg (mul_nonneg hC_pos.le hA_nn) (qWeight_nonneg q)
  · by_cases hk_le : k ≤ 1
    · set B : Set (E d) := {ξ : E d | kin ξ ≤ 16}
      have hB_eq : B = Metric.closedBall (0 : E d) (4 / (2 * Real.pi)) := kin_le_16_eq_closedBall
      have hB_meas : MeasurableSet B := by
        rw [hB_eq]
        exact Metric.isClosed_closedBall.measurableSet
      have hB_fin : volume B < ⊤ := by
        rw [hB_eq]
        exact measure_closedBall_lt_top
      haveI : IsFiniteMeasure (volume.restrict B) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin⟩
      have hbound_diff : ∀ ξ : E d, kin ξ ≤ 16 → |kin (ξ + q) - kin ξ| ≤ 9 * k := by
        intro ξ hξ
        have hp_le : 2 * Real.pi * ‖ξ‖ ≤ 4 := by
          have hnn : 0 ≤ 2 * Real.pi * ‖ξ‖ := by positivity
          have hsq : (2 * Real.pi * ‖ξ‖) ^ 2 = kin ξ := rfl
          nlinarith
        have h1 := abs_kin_add_sub_le ξ q
        nlinarith
      set h' : E d → ℝ := fun ξ => min (h ξ) (9 * k)
      have hh'_cont : Continuous h' := hh_cont.min continuous_const
      have hh'_int_B : IntegrableOn h' B := by
        have hconst : IntegrableOn (fun _ : E d => 9 * k) B := integrable_const (9 * k)
        refine hconst.mono' hh'_cont.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
        have hnn : 0 ≤ h' ξ := le_min (sq_nonneg _) (by positivity)
        rw [Real.norm_of_nonneg hnn]
        exact min_le_right _ _
      have hh'_eq : ∀ ξ : E d, kin ξ ≤ 16 → h' ξ = h ξ := fun ξ hξ =>
        min_eq_left ((multiplier_le (θ := θ) ξ q).1.trans (hbound_diff ξ hξ))
      have hmain_h' : ∫ ξ in B, h' ξ ≤ C_main * qWeight q :=
        hC_main θ hθ q hk_pos hk_le h' hh'_int_B
          (fun ξ hξ => by rw [hh'_eq ξ hξ]; exact sq_nonneg _)
          (fun ξ hξ => by
            rw [hh'_eq ξ hξ]
            exact (multiplier_le (θ := θ) ξ q).1.trans (hbound_diff ξ hξ))
          (fun ξ hξ => by
            rw [hh'_eq ξ hξ]
            exact (multiplier_le (θ := θ) ξ q).2.2.1.trans
              (pow_le_pow_left₀ (abs_nonneg _) (hbound_diff ξ hξ) 2))
      have hint_B : ∫ ξ in B, f ξ ≤ C_main * A * qWeight q := by
        have h1 : ∫ ξ in B, f ξ ≤ ∫ ξ in B, h' ξ * A :=
          setIntegral_mono_on hf_int.integrableOn (hh'_int_B.mul_const A) hB_meas
            (fun ξ hξ => by
              change h ξ * M ξ ≤ h' ξ * A
              rw [hh'_eq ξ hξ]
              exact mul_le_mul_of_nonneg_left (hMA ξ) (sq_nonneg _))
        have h2 : ∫ ξ in B, h' ξ * A = (∫ ξ in B, h' ξ) * A := integral_mul_const A h'
        have h3 : (∫ ξ in B, h' ξ) * A ≤ (C_main * qWeight q) * A :=
          mul_le_mul_of_nonneg_right hmain_h' hA_nn
        linarith
      have hqW_ge_ksq : k ^ 2 ≤ qWeight q := by
        have hkin_q : kin q = k ^ 2 := rfl
        have hkin_le1 : kin q ≤ 1 := by rw [hkin_q]; nlinarith
        have hlogk_nn : 0 ≤ Real.log (1 / k) := Real.log_nonneg ((one_le_div hk_pos).mpr hk_le)
        unfold qWeight
        rw [min_eq_left hkin_le1, min_eq_left hk_le, hkin_q]
        nlinarith [sq_nonneg k]
      have hcompl_pw : ∀ ξ ∈ Bᶜ, f ξ ≤ 10 * k ^ 2 * ((1 + kin ξ) * M ξ) := by
        intro ξ hξ
        have hgt16 : 16 < kin ξ := lt_of_not_ge hξ
        set p : ℝ := 2 * Real.pi * ‖ξ‖
        have hp_nn : 0 ≤ p := by positivity
        have hp_sq : p ^ 2 = kin ξ := rfl
        have hp_gt4 : 4 < p := by nlinarith
        have hdiff_le : |kin (ξ + q) - kin ξ| ≤ 3 * p * k := by
          have h1 := abs_kin_add_sub_le ξ q
          change |kin (ξ + q) - kin ξ| ≤ 2 * p * k + k ^ 2 at h1
          nlinarith
        have hdiff_sq : |kin (ξ + q) - kin ξ| ^ 2 ≤ 9 * kin ξ * k ^ 2 := by
          have h1 : |kin (ξ + q) - kin ξ| ^ 2 ≤ (3 * p * k) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
          have h2 : (3 * p * k) ^ 2 = 9 * kin ξ * k ^ 2 := by rw [← hp_sq]; ring
          linarith
        have hkin_sub_pos : 0 < kin ξ - θ := by linarith [hθ.2]
        have habs_ge : 15 / 16 * kin ξ ≤ |kin ξ - θ| := by
          rw [abs_of_pos hkin_sub_pos]
          linarith [hθ.2]
        have hh_le : h ξ ≤ 10 * k ^ 2 := by
          have h1 : h ξ * (15 / 16 * kin ξ) ≤ h ξ * |kin ξ - θ| :=
            mul_le_mul_of_nonneg_left habs_ge (sq_nonneg _)
          have h2 : h ξ * |kin ξ - θ| ≤ |kin (ξ + q) - kin ξ| ^ 2 :=
            (multiplier_le (θ := θ) ξ q).2.2.1
          have h3 : h ξ * (15 / 16 * kin ξ) ≤ 9 * kin ξ * k ^ 2 := (h1.trans h2).trans hdiff_sq
          have hkin_pos : 0 < kin ξ := by linarith
          nlinarith
        calc f ξ = h ξ * M ξ := rfl
          _ ≤ (10 * k ^ 2) * M ξ := mul_le_mul_of_nonneg_right hh_le (hM_nn ξ)
          _ ≤ (10 * k ^ 2) * ((1 + kin ξ) * M ξ) :=
              mul_le_mul_of_nonneg_left (by nlinarith [kin_nonneg ξ, hM_nn ξ]) (by positivity)
      have hint_Bc : ∫ ξ in Bᶜ, f ξ ≤ 10 * A * qWeight q := by
        have h1 : ∫ ξ in Bᶜ, f ξ ≤ ∫ ξ in Bᶜ, 10 * k ^ 2 * ((1 + kin ξ) * M ξ) :=
          setIntegral_mono_on hf_int.integrableOn (hInt.const_mul (10 * k ^ 2)).integrableOn
            hB_meas.compl hcompl_pw
        have h2 : ∫ ξ in Bᶜ, 10 * k ^ 2 * ((1 + kin ξ) * M ξ) ≤
            ∫ ξ, 10 * k ^ 2 * ((1 + kin ξ) * M ξ) :=
          setIntegral_le_integral (hInt.const_mul (10 * k ^ 2))
            (ae_of_all _ fun ξ => mul_nonneg (by positivity)
              (mul_nonneg (by linarith [kin_nonneg ξ]) (hM_nn ξ)))
        have h3 : ∫ ξ, 10 * k ^ 2 * ((1 + kin ξ) * M ξ) =
            10 * k ^ 2 * ∫ ξ, (1 + kin ξ) * M ξ := integral_const_mul _ _
        have h4 : 10 * k ^ 2 * ∫ ξ, (1 + kin ξ) * M ξ ≤ 10 * k ^ 2 * A :=
          mul_le_mul_of_nonneg_left hInt_le (by positivity)
        have h5 : 10 * A * k ^ 2 ≤ 10 * A * qWeight q :=
          mul_le_mul_of_nonneg_left hqW_ge_ksq (by positivity)
        linarith
      have hsplit : (∫ ξ in B, f ξ) + (∫ ξ in Bᶜ, f ξ) = ∫ ξ, f ξ :=
        integral_add_compl hB_meas hf_int
      have hC_ge : C_main + 10 ≤ C := le_max_left _ _
      have hC_mul : (C_main + 10) * (A * qWeight q) ≤ C * (A * qWeight q) :=
        mul_le_mul_of_nonneg_right hC_ge (mul_nonneg hA_nn (qWeight_nonneg q))
      calc ∫ ξ : E d, (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M ξ
          = (∫ ξ in B, f ξ) + (∫ ξ in Bᶜ, f ξ) := hsplit.symm
        _ ≤ C_main * A * qWeight q + 10 * A * qWeight q := by linarith
        _ = (C_main + 10) * (A * qWeight q) := by ring
        _ ≤ C * (A * qWeight q) := hC_mul
        _ = C * A * qWeight q := by ring
    · have hk_gt : 1 < k := lt_of_not_ge hk_le
      have hqW_ge_ksq : k ^ 2 ≤ qWeight q := by
        have hkin_q : kin q = k ^ 2 := rfl
        have hkin_ge1 : 1 ≤ kin q := by rw [hkin_q]; nlinarith
        unfold qWeight
        rw [min_eq_right hkin_ge1, min_eq_right hk_gt.le, div_one, Real.log_one, hkin_q]
        nlinarith
      have hpw : ∀ ξ : E d, f ξ ≤ 2 * k ^ 2 * ((1 + kin ξ) * M ξ) := by
        intro ξ
        set p : ℝ := 2 * Real.pi * ‖ξ‖
        have hp_sq : p ^ 2 = kin ξ := rfl
        have h1 : h ξ ≤ 2 * p * k + k ^ 2 :=
          (multiplier_le (θ := θ) ξ q).1.trans (abs_kin_add_sub_le ξ q)
        have hkp : p ^ 2 ≤ k ^ 2 * p ^ 2 := le_mul_of_one_le_left (sq_nonneg p) (by nlinarith)
        have h2 : 2 * p * k + k ^ 2 ≤ 2 * k ^ 2 * (1 + kin ξ) := by
          rw [← hp_sq]
          nlinarith [sq_nonneg (p - k)]
        have h3 : h ξ * M ξ ≤ (2 * k ^ 2 * (1 + kin ξ)) * M ξ :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (hM_nn ξ)
        simpa [f, mul_assoc] using h3
      have hint_le : ∫ ξ, f ξ ≤ 2 * k ^ 2 * A := by
        calc ∫ ξ, f ξ
            ≤ ∫ ξ, 2 * k ^ 2 * ((1 + kin ξ) * M ξ) :=
              integral_mono hf_int (hInt.const_mul (2 * k ^ 2)) hpw
          _ = 2 * k ^ 2 * ∫ ξ, (1 + kin ξ) * M ξ := integral_const_mul _ _
          _ ≤ 2 * k ^ 2 * A := mul_le_mul_of_nonneg_left hInt_le (by positivity)
      have h2_le_C : 2 ≤ C := le_max_right _ _
      have h1 : 2 * A * k ^ 2 ≤ 2 * A * qWeight q :=
        mul_le_mul_of_nonneg_left hqW_ge_ksq (by positivity)
      have h2 : 2 * (A * qWeight q) ≤ C * (A * qWeight q) :=
        mul_le_mul_of_nonneg_right h2_le_C (mul_nonneg hA_nn (qWeight_nonneg q))
      linarith

end OptimalBalls

end
