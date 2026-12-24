-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Surface
public import OptimalBalls.Scaling

/-! # Lower bounds for `V(Ω)`, translations and the perimeter -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}
variable {Ω : Set (E d)}

set_option quotPrecheck false
local notation "B1" => Metric.closedBall (0 : E d) 1
local notation "B2" => Metric.closedBall (0 : E d) (1 / 2)
local notation "VV" => (volume : Measure (E d))
local notation "mr(" s ")" => volume.real s
local notation "DD(" f ")" => fderiv ℝ f
local notation "ee(" i ")" => EuclideanSpace.single i 1
local notation "PP(" Ω ")" => {p : E d × E d | p.2 ∈ Ω ∧ p.2 - p.1 ∈ Ω}
local notation "sD(" Ω ", " z ")" => mr(symmDiff Ω (translate Ω z))

private lemma meas_translate (hΩ : MeasurableSet Ω) (z : E d) :
   MeasurableSet (translate Ω z) := by
 have h : Measurable fun x : E d => x - z := measurable_id.sub_const z
 exact h hΩ

private lemma vol_translate_ne (hvol : volume Ω ≠ ⊤) (z : E d) :
   volume (translate Ω z) ≠ ⊤ := by
 rw [volume_translate]
 exact hvol

theorem symmDiff_translate_add_le {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) (z w : E d) :
    volume.real (symmDiff Ω (translate Ω (z + w)))
      ≤ volume.real (symmDiff Ω (translate Ω z)) + volume.real (symmDiff Ω (translate Ω w)) := by
 have h1 := measureReal_symmDiff_le (μ := VV) (s := Ω) (t := translate Ω z)
   (translate Ω (z + w)) hvol (vol_translate_ne hvol z)
 have h2 : symmDiff (translate Ω z) (translate Ω (z + w)) = translate (symmDiff Ω (translate Ω w)) z := by
   ext x
   have e : x - (z + w) = x - z - w := (sub_sub x z w).symm
   simp only [translate, mem_symmDiff, Set.mem_ofPred_eq, e]
 have h3 : mr(translate (symmDiff Ω (translate Ω w)) z) = sD(Ω, w) :=
   congrArg ENNReal.toReal (volume_translate _ _)
 rw [h2, h3] at h1
 exact h1

theorem continuous_symmDiff_translate {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) :
    Continuous fun z => volume.real (symmDiff Ω (translate Ω z)) := by
 have hF := (symmDiff_fourier hΩ hvol 0).1
 have e : (fun z : E d => sD(Ω, z)) = fun z : E d => ∫ K : E d,
     2 * (1 - Real.cos (2 * Real.pi * inner ℝ K z)) * ‖𝓕 (Ω.indicator (fun _ => (1 : ℂ))) K‖ ^ 2 :=
   funext fun z => (symmDiff_fourier hΩ hvol z).2
 rw [e]
 refine continuous_of_dominated
   (bound := fun K : E d => 4 * ‖𝓕 (Ω.indicator (fun _ => (1 : ℂ))) K‖ ^ 2)
   (fun z => ?_) (fun z => ?_) (hF.const_mul 4) ?_
 · have h1 : Continuous fun K : E d => inner ℝ K z := continuous_id.inner continuous_const
   have h2 : Continuous fun K : E d => 2 * (1 - Real.cos (2 * Real.pi * inner ℝ K z)) :=
     continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul h1)))
   exact h2.aestronglyMeasurable.mul hF.aestronglyMeasurable
 · refine .of_forall fun K => ?_
   have h1 := Real.neg_one_le_cos (2 * Real.pi * inner ℝ K z)
   have h2 := Real.cos_le_one (2 * Real.pi * inner ℝ K z)
   have h3 : 0 ≤ 2 * (1 - Real.cos (2 * Real.pi * inner ℝ K z)) := by linarith
   rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3 (sq_nonneg _))]
   exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
 · refine .of_forall fun K => ?_
   have h1 : Continuous fun z : E d => inner ℝ K z := continuous_const.inner continuous_id
   exact (continuous_const.mul (continuous_const.sub
     (Real.continuous_cos.comp (continuous_const.mul h1)))).mul continuous_const

private lemma g_int (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) :
   Integrable ((B1).indicator fun z => sD(Ω, z)) :=
 ((continuous_symmDiff_translate hΩ hvol).continuousOn.integrableOn_compact
   (isCompact_closedBall (0 : E d) 1)).integrable_indicator measurableSet_closedBall

private lemma g_integral (Ω : Set (E d)) :
   ∫ z, (B1).indicator (fun z => sD(Ω, z)) z = vExc Ω :=
 integral_indicator measurableSet_closedBall

private lemma g_nonneg (Ω : Set (E d)) (z : E d) :
   0 ≤ (B1).indicator (fun z => sD(Ω, z)) z :=
 indicator_nonneg (fun _ _ => measureReal_nonneg) z

private lemma vExc_nonneg (Ω : Set (E d)) : 0 ≤ vExc Ω := by
 rw [← g_integral]
 exact integral_nonneg (g_nonneg Ω)

private lemma sd_smul (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) (u : E d) (n : ℕ) :
   sD(Ω, ((n : ℝ) • u)) ≤ (n : ℝ) * sD(Ω, u) := by
 induction n with
 | zero =>
   have h : translate Ω (((0 : ℕ) : ℝ) • u) = Ω := by
     ext x
     simp [translate]
   rw [h, symmDiff_self]
   simp
 | succ n ih =>
   have e : ((n + 1 : ℕ) : ℝ) • u = (n : ℝ) • u + u := by
     rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
   have h := symmDiff_translate_add_le hΩ hvol ((n : ℝ) • u) u
   rw [e, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
   linarith

private lemma meas_pairs (hΩ : MeasurableSet Ω) :
   MeasurableSet PP(Ω) := by
 have h1 : Measurable fun p : E d × E d => p.2 := measurable_snd
 have h2 : Measurable fun p : E d × E d => p.2 - p.1 := measurable_snd.sub measurable_fst
 exact (h1 hΩ).inter (h2 hΩ)

private lemma lint_inter (hΩ : MeasurableSet Ω) :
   ∫⁻ z : E d, volume (Ω ∩ translate Ω z) = volume Ω * volume Ω := by
 have h1 := Measure.prod_apply (μ := VV) (ν := VV)
   (meas_pairs hΩ)
 have h2 := Measure.prod_apply_symm (μ := VV) (ν := VV)
   (meas_pairs hΩ)
 have h3 : ∀ y : E d, volume ((fun z : E d => (z, y)) ⁻¹' PP(Ω))
     = Ω.indicator (fun _ => volume Ω) y := by
   intro y
   by_cases hy : y ∈ Ω
   · have e : (fun z : E d => (z, y)) ⁻¹' PP(Ω)
         = (fun z : E d => y - z) ⁻¹' Ω := by
       ext z
       exact ⟨fun h => (show y ∈ Ω ∧ y - z ∈ Ω from h).2, fun h => show y ∈ Ω ∧ y - z ∈ Ω from ⟨hy, h⟩⟩
     rw [indicator_of_mem hy, e]
     exact (Measure.measurePreserving_sub_left VV y).measure_preimage hΩ.nullMeasurableSet
   · have e : (fun z : E d => (z, y)) ⁻¹' PP(Ω) = ∅ :=
       Set.eq_empty_of_forall_notMem fun z h => hy (show y ∈ Ω ∧ y - z ∈ Ω from h).1
     rw [indicator_of_notMem hy, e, measure_empty]
 have h4 : ∫⁻ z : E d, volume (Ω ∩ translate Ω z)
     = ∫⁻ z : E d, volume (Prod.mk z ⁻¹' PP(Ω)) := rfl
 rw [h4, ← h1, h2, lintegral_congr h3]
 exact lintegral_indicator_const hΩ _

private lemma int_inter_le (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) (B : Set (E d)) :
   ∫ z in B, mr(Ω ∩ translate Ω z) ≤ mr(Ω) * mr(Ω) := by
 have hm : Measurable fun z : E d => volume (Ω ∩ translate Ω z) :=
   measurable_measure_prodMk_left (ν := VV) (meas_pairs hΩ)
 have h1 : ∫ z in B, mr(Ω ∩ translate Ω z) = (∫⁻ z in B, volume (Ω ∩ translate Ω z)).toReal :=
   integral_toReal hm.aemeasurable (.of_forall fun z =>
     lt_of_le_of_lt (measure_mono Set.inter_subset_left) hvol.lt_top)
 have h2 : ∫⁻ z in B, volume (Ω ∩ translate Ω z) ≤ volume Ω * volume Ω :=
   (setLIntegral_le_lintegral B _).trans (lint_inter hΩ).le
 have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top hvol hvol) h2
 rw [ENNReal.toReal_mul] at h3
 rw [h1]
 exact h3

private lemma inter_eq (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) (z : E d) :
   mr(Ω ∩ translate Ω z) = mr(Ω) - 1 / 2 * sD(Ω, z) := by
 have hT := meas_translate hΩ z
 have hTv := vol_translate_ne hvol z
 have h1 := measureReal_symmDiff_eq (μ := VV) hΩ hT hvol hTv
 have h2 := measureReal_inter_add_sdiff (μ := VV) (s := Ω) hT hvol
 have h3 := measureReal_inter_add_sdiff (μ := VV) (s := translate Ω z) hΩ hTv
 have h4 : mr(translate Ω z) = mr(Ω) := congrArg ENNReal.toReal (volume_translate _ _)
 rw [Set.inter_comm, h4] at h3
 linarith

private lemma finrank_E : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin

private lemma vol_ball_nat (k : ℕ) : mr(Metric.closedBall (0 : E d) k)
   = (k : ℝ) ^ d * mr(B1) := by
 have h := Measure.addHaar_real_closedBall' VV 0 (Nat.cast_nonneg (α := ℝ) k)
 rw [finrank_E] at h
 exact h

private lemma ball_lower (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) (k : ℕ)
   (hk : 2 * mr(Ω) ≤ (k : ℝ) ^ d * mr(B1)) :
   (k : ℝ) ^ d * mr(B1) * mr(Ω)
     ≤ ∫ z in Metric.closedBall (0 : E d) k, sD(Ω, z) := by
 have hv : 0 ≤ mr(Ω) := measureReal_nonneg
 have hc : IsCompact (Metric.closedBall (0 : E d) k) := isCompact_closedBall _ _
 have i1 : IntegrableOn (fun _ : E d => mr(Ω)) (Metric.closedBall (0 : E d) k) :=
   continuousOn_const.integrableOn_compact hc
 have i2 : IntegrableOn (fun z : E d => sD(Ω, z)) (Metric.closedBall (0 : E d) k) :=
   (continuous_symmDiff_translate hΩ hvol).continuousOn.integrableOn_compact hc
 have h1 := int_inter_le hΩ hvol (Metric.closedBall (0 : E d) k)
 have h2 : ∫ z in Metric.closedBall (0 : E d) k, mr(Ω ∩ translate Ω z)
     = mr(Metric.closedBall (0 : E d) k) * mr(Ω)
       - 1 / 2 * ∫ z in Metric.closedBall (0 : E d) k, sD(Ω, z) := by
   have e : (fun z : E d => mr(Ω ∩ translate Ω z))
       = fun z : E d => mr(Ω) - 1 / 2 * sD(Ω, z) := funext fun z => inter_eq hΩ hvol z
   rw [e, integral_sub i1 (i2.const_mul (1 / 2)), setIntegral_const, smul_eq_mul, integral_const_mul]
 rw [h2, vol_ball_nat] at h1
 have h3 := mul_le_mul_of_nonneg_right hk hv
 linarith

private lemma ball_upper (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {k : ℕ} (hk : 0 < k) :
   ∫ z in Metric.closedBall (0 : E d) k, sD(Ω, z) ≤ (k : ℝ) ^ d * (k * vExc Ω) := by
 have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
 have hcont := continuous_symmDiff_translate hΩ hvol
 have hc : IsCompact B1 := isCompact_closedBall _ _
 have h1 := Measure.setIntegral_comp_smul_of_pos VV (fun z : E d => sD(Ω, z))
   B1 hk'
 rw [smul_unitClosedBall, Real.norm_of_nonneg hk'.le, finrank_E, smul_eq_mul] at h1
 have i1 : IntegrableOn (fun z : E d => sD(Ω, ((k : ℝ) • z))) B1 :=
   (hcont.comp (continuous_const_smul (k : ℝ))).continuousOn.integrableOn_compact hc
 have i2 : IntegrableOn (fun z : E d => (k : ℝ) * sD(Ω, z)) B1 :=
   (continuous_const.mul hcont).continuousOn.integrableOn_compact hc
 have h2 : ∫ z in B1, sD(Ω, ((k : ℝ) • z))
     ≤ ∫ z in B1, (k : ℝ) * sD(Ω, z) :=
   setIntegral_mono_on i1 i2 measurableSet_closedBall fun z _ => sd_smul hΩ hvol z k
 have h3 : ∫ z in B1, (k : ℝ) * sD(Ω, z) = k * vExc Ω :=
   integral_const_mul _ _
 have h4 : ((k : ℝ) ^ d)⁻¹ * ∫ z in Metric.closedBall (0 : E d) k, sD(Ω, z) ≤ k * vExc Ω :=
   h1.symm.le.trans (h2.trans h3.le)
 exact (inv_mul_le_iff₀ (pow_pos hk' d)).1 h4

private lemma vExc_nat (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {k : ℕ} (hk : 0 < k)
   (h : 2 * mr(Ω) ≤ (k : ℝ) ^ d * mr(B1)) :
   mr(B1) * mr(Ω) ≤ k * vExc Ω := by
 have h1 := (ball_lower hΩ hvol k h).trans (ball_upper hΩ hvol hk)
 rw [mul_assoc] at h1
 exact le_of_mul_le_mul_left h1 (pow_pos (Nat.cast_pos.2 hk) d)

private lemma vol_ball_pos {r : ℝ} (hr : 0 < r) : 0 < mr(Metric.closedBall (0 : E d) r) :=
 ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ hr).ne'
   (isCompact_closedBall _ _).measure_lt_top.ne

private lemma choose_scale (hd : 1 ≤ d) {b v V : ℝ} (hb : 0 < b) (hv : 0 < v) (hV : 0 ≤ V)
   (h : ∀ k : ℕ, 0 < k → 2 * v ≤ (k : ℝ) ^ d * b → b * v ≤ k * V) :
   b / ((2 / b) ^ ((d : ℝ)⁻¹) + 1) * min v (v ^ (1 - 1 / (d : ℝ))) ≤ V := by
 have hd0 : d ≠ 0 := by omega
 have ha : 0 < (2 / b) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
 have hy : 0 < v ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos hv _
 have had : ((2 / b) ^ ((d : ℝ)⁻¹)) ^ d = 2 / b := Real.rpow_inv_natCast_pow (by positivity) hd0
 have hyd : (v ^ ((d : ℝ)⁻¹)) ^ d = v := Real.rpow_inv_natCast_pow hv.le hd0
 have hvy : v ^ (1 - 1 / (d : ℝ)) = v / v ^ ((d : ℝ)⁻¹) := by
   rw [one_div, Real.rpow_sub hv, Real.rpow_one]
 rw [hvy]
 generalize (2 / b) ^ ((d : ℝ)⁻¹) = a at *
 generalize v ^ ((d : ℝ)⁻¹) = y at *
 have hay : 0 < a * y := mul_pos ha hy
 have hk0 : 0 < ⌈a * y⌉₊ := Nat.ceil_pos.2 hay
 have hk1 : a * y ≤ (⌈a * y⌉₊ : ℝ) := Nat.le_ceil _
 have hk2 : (⌈a * y⌉₊ : ℝ) < a * y + 1 := Nat.ceil_lt_add_one hay.le
 have hp : 2 / b * v ≤ (⌈a * y⌉₊ : ℝ) ^ d := by
   have h1 := pow_le_pow_left₀ hay.le hk1 d
   rwa [mul_pow, had, hyd] at h1
 have hq : 2 * v ≤ (⌈a * y⌉₊ : ℝ) ^ d * b := by
   have h1 := mul_le_mul_of_nonneg_right hp hb.le
   have h2 : 2 / b * v * b = 2 * v := by field_simp
   rwa [h2] at h1
 have h3 := h _ hk0 hq
 have h4 : b * v ≤ (a * y + 1) * V := h3.trans (mul_le_mul_of_nonneg_right hk2.le hV)
 rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
 rcases le_total y 1 with h1 | h1
 · have h5 : b * min v (v / y) ≤ b * v := mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le
   have h6 : 0 ≤ a * (1 - y) * V := mul_nonneg (mul_nonneg ha.le (by linarith)) hV
   nlinarith
 · have h5 : b * min v (v / y) ≤ b * (v / y) := mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le
   refine h5.trans ?_
   rw [← mul_div_assoc, div_le_iff₀ hy]
   have h6 : 0 ≤ (y - 1) * V := mul_nonneg (by linarith) hV
   nlinarith

/-- The bound (2.6) of the paper. -/
theorem vExc_lower (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ Ω : Set (E d), MeasurableSet Ω → volume Ω ≠ ⊤ →
    c * min (volume.real Ω) (volume.real Ω ^ (1 - 1 / (d : ℝ))) ≤ vExc Ω := by
 have hb : 0 < mr(B1) := vol_ball_pos one_pos
 have ha : 0 < (2 / mr(B1)) ^ ((d : ℝ)⁻¹) :=
   Real.rpow_pos_of_pos (div_pos two_pos hb) _
 refine ⟨mr(B1)
   / ((2 / mr(B1)) ^ ((d : ℝ)⁻¹) + 1),
   div_pos hb (by linarith), fun Ω hΩ hvol => ?_⟩
 have hv0 : 0 ≤ mr(Ω) := measureReal_nonneg
 rcases hv0.eq_or_lt with h0 | hv
 · have h1 : min (mr(Ω)) (mr(Ω) ^ (1 - 1 / (d : ℝ))) ≤ 0 :=
     (min_le_left _ _).trans h0.symm.le
   exact (mul_nonpos_of_nonneg_of_nonpos (div_pos hb (by linarith)).le h1).trans (vExc_nonneg Ω)
 · exact choose_scale hd hb hv (vExc_nonneg Ω) fun k hk h => vExc_nat hΩ hvol hk h

private lemma half_ball {g : E d → ℝ} (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x) (z : E d) (s : ℝ)
   (hs : ∀ w ∈ B2, s ≤ g w + g (z - w)) :
   mr(B2) * s ≤ 2 * ∫ x, g x := by
 have hg' : Integrable fun w => g (z - w) := hg.comp_sub_left z
 have h2 : Integrable fun w => g w + g (z - w) := hg.add hg'
 have h3 : ∫ w, (g w + g (z - w)) = 2 * ∫ x, g x := by
   rw [integral_add hg hg', integral_sub_left_eq_self g volume z]
   ring
 have i1 : IntegrableOn (fun _ : E d => s) B2 :=
   continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
 have h4 : ∫ _ in B2, s
     ≤ ∫ w in B2, (g w + g (z - w)) :=
   setIntegral_mono_on i1 h2.integrableOn measurableSet_closedBall hs
 have h5 : ∫ w in B2, (g w + g (z - w)) ≤ ∫ w, (g w + g (z - w)) :=
   setIntegral_le_integral h2 (Eventually.of_forall fun w => add_nonneg (hg0 _) (hg0 _))
 rw [setIntegral_const, smul_eq_mul] at h4
 linarith

private lemma sd_small (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {z : E d}
   (hz : ‖z‖ ≤ 1 / 2) :
   mr(B2) * sD(Ω, z) ≤ 2 * vExc Ω := by
 rw [← g_integral]
 refine half_ball (g_int hΩ hvol) (g_nonneg Ω) z _ fun w hw => ?_
 have hw' : ‖w‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hw
 have h1 : w ∈ B1 := mem_closedBall_zero_iff.2 (by linarith)
 have h2 : z - w ∈ B1 :=
   mem_closedBall_zero_iff.2 ((norm_sub_le z w).trans (by linarith))
 have h3 := symmDiff_translate_add_le hΩ hvol w (z - w)
 rw [add_sub_cancel] at h3
 rw [indicator_of_mem h1, indicator_of_mem h2]
 exact h3

theorem symmDiff_translate_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set (E d), MeasurableSet Ω → volume Ω ≠ ⊤ →
    ∀ z : E d, volume.real (symmDiff Ω (translate Ω z)) ≤ C * (1 + ‖z‖) * vExc Ω := by
 have hβ : 0 < mr(B2) := vol_ball_pos (by norm_num)
 refine ⟨4 / mr(B2), div_pos four_pos hβ, fun Ω hΩ hvol z => ?_⟩
 have hz := norm_nonneg z
 have hn0 : (0 : ℝ) < ((⌈2 * ‖z‖⌉₊ + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
 have hn1 : 2 * ‖z‖ ≤ ((⌈2 * ‖z‖⌉₊ + 1 : ℕ) : ℝ) := by
   have := Nat.le_ceil (2 * ‖z‖)
   push_cast
   linarith
 have hn2 : ((⌈2 * ‖z‖⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * ‖z‖ + 2 := by
   have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ‖z‖ by linarith)
   push_cast
   linarith
 generalize ⌈2 * ‖z‖⌉₊ + 1 = n at hn0 hn1 hn2
 have hu : ‖(n : ℝ)⁻¹ • z‖ ≤ 1 / 2 := by
   rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn0.le), inv_mul_le_iff₀ hn0]
   linarith
 have h1 := sd_smul hΩ hvol ((n : ℝ)⁻¹ • z) n
 rw [smul_inv_smul₀ hn0.ne'] at h1
 have h2 := sd_small hΩ hvol hu
 have h3 : sD(Ω, ((n : ℝ)⁻¹ • z)) ≤ 2 * vExc Ω / mr(B2) :=
   (le_div_iff₀ hβ).2 ((mul_comm _ _).trans_le h2)
 calc sD(Ω, z) ≤ (n : ℝ) * sD(Ω, ((n : ℝ)⁻¹ • z)) := h1
   _ ≤ (2 * ‖z‖ + 2) * (2 * vExc Ω / mr(B2)) :=
       mul_le_mul hn2 h3 measureReal_nonneg (by linarith)
   _ = 4 / mr(B2) * (1 + ‖z‖) * vExc Ω := by ring

private lemma bint {A : Set (E d)} (hA : volume A ≠ ⊤) {f : E d → ℝ} (hf : Continuous f) {C : ℝ}
   (hC : ∀ x, |f x| ≤ C) : IntegrableOn f A :=
 IntegrableOn.of_bound hA.lt_top hf.aestronglyMeasurable C (.of_forall hC)

private lemma cshift {f : E d → ℝ} (hf : Continuous f) (x : E d) : Continuous fun y : E d => f (y + x) :=
 hf.comp (continuous_id.add continuous_const)

private lemma cshift' {f : E d → ℝ} (hf : Continuous f) (y : E d) : Continuous fun x : E d => f (y + x) :=
 hf.comp (continuous_const.add continuous_id)

private lemma shift_eq (hΩ : MeasurableSet Ω) (f : E d → ℝ) (x : E d) :
   ∫ y in Ω, f (y + x) = ∫ y, (translate Ω x).indicator f y := by
 have key : ∀ y, Ω.indicator (fun y => f (y + x)) y = (translate Ω x).indicator f (y + x) := by
   intro y
   have hiff : y + x ∈ translate Ω x ↔ y ∈ Ω := by
     simp only [translate, Set.mem_ofPred_eq, add_sub_cancel_right]
   by_cases hy : y ∈ Ω
   · rw [indicator_of_mem hy, indicator_of_mem (hiff.2 hy)]
   · rw [indicator_of_notMem hy, indicator_of_notMem fun h => hy (hiff.1 h)]
 calc ∫ y in Ω, f (y + x) = ∫ y, Ω.indicator (fun y => f (y + x)) y := (integral_indicator hΩ).symm
   _ = ∫ y, (translate Ω x).indicator f (y + x) := integral_congr_ae (.of_forall key)
   _ = ∫ y, (translate Ω x).indicator f y :=
       integral_add_right_eq_self (μ := VV) ((translate Ω x).indicator f) x

private lemma shift_diff (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {f : E d → ℝ}
   (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : E d) :
   |(∫ y in Ω, f (y + x)) - ∫ y in Ω, f y| ≤ C * sD(Ω, x) := by
 have hT := meas_translate hΩ x
 have hTv := vol_translate_ne hvol x
 have hS : MeasurableSet (symmDiff Ω (translate Ω x)) := hΩ.symmDiff hT
 have hSv : volume (symmDiff Ω (translate Ω x)) ≠ ⊤ := measure_symmDiff_ne_top hvol hTv
 have i1 : Integrable ((translate Ω x).indicator f) := (bint hTv hf hC).integrable_indicator hT
 have i2 : Integrable (Ω.indicator f) := (bint hvol hf hC).integrable_indicator hΩ
 have i3 : Integrable ((symmDiff Ω (translate Ω x)).indicator fun _ => C) :=
   (bint hSv continuous_const (fun _ => le_refl |C|)).integrable_indicator hS
 have hp : ∀ y, ‖(translate Ω x).indicator f y - Ω.indicator f y‖
     ≤ (symmDiff Ω (translate Ω x)).indicator (fun _ => C) y := by
   intro y
   by_cases h1 : y ∈ Ω <;> by_cases h2 : y ∈ translate Ω x
   · have hs : y ∉ symmDiff Ω (translate Ω x) := fun h =>
       (mem_symmDiff.1 h).elim (fun h => h.2 h2) (fun h => h.2 h1)
     rw [indicator_of_mem h2, indicator_of_mem h1, indicator_of_notMem hs, sub_self, norm_zero]
   · have hs : y ∈ symmDiff Ω (translate Ω x) := mem_symmDiff.2 (Or.inl ⟨h1, h2⟩)
     rw [indicator_of_notMem h2, indicator_of_mem h1, indicator_of_mem hs, zero_sub, norm_neg]
     exact hC y
   · have hs : y ∈ symmDiff Ω (translate Ω x) := mem_symmDiff.2 (Or.inr ⟨h2, h1⟩)
     rw [indicator_of_mem h2, indicator_of_notMem h1, indicator_of_mem hs, sub_zero]
     exact hC y
   · have hs : y ∉ symmDiff Ω (translate Ω x) := fun h =>
       (mem_symmDiff.1 h).elim (fun h => h1 h.1) (fun h => h2 h.1)
     rw [indicator_of_notMem h2, indicator_of_notMem h1, indicator_of_notMem hs, sub_self,
       norm_zero]
 have h := norm_integral_le_of_norm_le i3 (.of_forall hp)
 rw [integral_sub i1 i2, ← shift_eq hΩ f x, integral_indicator hΩ, integral_indicator_const C hS,
   smul_eq_mul, mul_comm] at h
 exact h

private lemma cont_avg (hvol : volume Ω ≠ ⊤) {f : E d → ℝ}
   (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Continuous fun x : E d => ∫ y in Ω, f (y + x) := by
 have hb : Integrable (fun _ : E d => C) (volume.restrict Ω) :=
   bint hvol continuous_const (fun _ => le_refl |C|)
 exact continuous_of_dominated (fun x => (cshift hf x).aestronglyMeasurable)
   (fun x => .of_forall fun y => hC (y + x)) hb
   (.of_forall fun y => cshift' hf y)

private lemma cc_int {a b : E d → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) (hb : Continuous b) :
   Integrable fun x => a x * b x := by
 have h : HasCompactSupport fun x => a x * b x := HasCompactSupport.mul_right hac
 exact (ha.mul hb).integrable_of_hasCompactSupport h

private lemma avg_bound (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {a f : E d → ℝ}
   (ha0 : ∀ x, x ∉ B1 → a x = 0) {A : ℝ} (hA : ∀ x, |a x| ≤ A)
   (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
   |∫ x, a x * ((∫ y in Ω, f (y + x)) - ∫ y in Ω, f y)| ≤ A * C * vExc Ω := by
 have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
 have hp : ∀ x, ‖a x * ((∫ y in Ω, f (y + x)) - ∫ y in Ω, f y)‖
     ≤ A * C * (B1).indicator (fun z => sD(Ω, z)) x := by
   intro x
   by_cases hx : x ∈ B1
   · rw [indicator_of_mem hx, norm_mul, mul_assoc]
     exact mul_le_mul (hA x) (shift_diff hΩ hvol hf hC x) (norm_nonneg _) hA0
   · rw [indicator_of_notMem hx, ha0 x hx, zero_mul, norm_zero, mul_zero]
 have h := norm_integral_le_of_norm_le ((g_int hΩ hvol).const_mul (A * C)) (.of_forall hp)
 rw [integral_const_mul, g_integral] at h
 exact h

private lemma swap_avg (hvol : volume Ω ≠ ⊤) {a f : E d → ℝ}
   (ha : Continuous a) (hac : HasCompactSupport a) (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
   ∫ x, a x * ∫ y in Ω, f (y + x) = ∫ y in Ω, ∫ x, a x * f (y + x) := by
 have hC0 : Integrable (fun _ : E d => C) (volume.restrict Ω) :=
   bint hvol continuous_const (fun _ => le_refl |C|)
 have hai : Integrable a := ha.integrable_of_hasCompactSupport hac
 have h1 : Integrable (fun p : E d × E d => ‖a p.1‖ * C) (volume.prod (volume.restrict Ω)) :=
   hai.norm.mul_prod hC0
 have hcont : Continuous fun p : E d × E d => a p.1 * f (p.2 + p.1) :=
   (ha.comp continuous_fst).mul (hf.comp (continuous_snd.add continuous_fst))
 have hi : Integrable (fun p : E d × E d => a p.1 * f (p.2 + p.1)) (volume.prod (volume.restrict Ω)) := by
   refine h1.mono' hcont.aestronglyMeasurable (.of_forall fun p => ?_)
   change ‖a p.1 * f (p.2 + p.1)‖ ≤ ‖a p.1‖ * C
   rw [norm_mul]
   exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
 calc ∫ x, a x * ∫ y in Ω, f (y + x) = ∫ x, ∫ y in Ω, a x * f (y + x) :=
       integral_congr_ae (.of_forall fun x => (integral_const_mul _ _).symm)
   _ = ∫ y in Ω, ∫ x, a x * f (y + x) := integral_integral_swap (f := fun x y => a x * f (y + x)) hi

private lemma cont_fd {a : E d → ℝ} (ha : ContDiff ℝ 1 a) (v : E d) : Continuous fun x => DD(a) x v :=
 (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma ibp_point {a g : E d → ℝ} (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a)
   (hg : ContDiff ℝ 1 g) (v y : E d) :
   ∫ x, a x * DD(g) (y + x) v = -∫ x, DD(a) x v * g (y + x) := by
 have e : ∀ x, DD(fun x => g (y + x)) x = DD(g) (y + x) := fun x => fderiv_comp_add_left y
 have i1 : Integrable fun x => DD(a) x v * g (y + x) :=
   cc_int (cont_fd ha v) (hac.fderiv_apply ℝ v) (cshift' hg.continuous y)
 have i2 : Integrable fun x => a x * DD(fun x => g (y + x)) x v := by
   simp only [e]
   exact cc_int ha.continuous hac (cshift' (cont_fd hg v) y)
 have i3 : Integrable fun x => a x * g (y + x) := cc_int ha.continuous hac (cshift' hg.continuous y)
 have hgd : Differentiable ℝ fun x => g (y + x) :=
   (hg.differentiable one_ne_zero).comp ((differentiable_const y).add differentiable_id)
 have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := VV)
   (f := a) (g := fun x => g (y + x)) (v := v) i1 i2 i3
   (fun x _ => ha.differentiable one_ne_zero x) (fun x _ => hgd x)
 simp only [e] at h
 exact h

private lemma int_fd_zero {a : E d → ℝ} (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a) (v : E d) :
   ∫ x, DD(a) x v = 0 := by
 have h := ibp_point ha hac (contDiff_const (c := (1 : ℝ))) v 0
 have e : ∀ x : E d, DD(fun _ : E d => (1 : ℝ)) x v = 0 := fun x => by
   rw [fderiv_const_apply]
   rfl
 simp only [e, mul_zero, integral_zero, mul_one] at h
 linarith

private lemma term_bound (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {a g : E d → ℝ}
   (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a)
   (ha0 : ∀ x, x ∉ B1 → a x = 0) (v : E d) {L : ℝ}
   (hL : ∀ x, |DD(a) x v| ≤ L) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
   {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
   |∫ x, a x * ∫ y in Ω, DD(g) (y + x) v| ≤ L * C * vExc Ω := by
 obtain ⟨B, hB⟩ := (cont_fd hg v).bounded_above_of_compact_support (hgc.fderiv_apply ℝ v)
 have hac' : HasCompactSupport fun x => DD(a) x v := hac.fderiv_apply ℝ v
 have hs : Function.support a ⊆ B1 := fun x hx => by
   by_contra h
   exact hx (ha0 x h)
 have ht : tsupport a ⊆ B1 := closure_minimal hs Metric.isClosed_closedBall
 have hd0 : ∀ x, x ∉ B1 → DD(a) x v = 0 := fun x hx => by
   rw [fderiv_of_notMem_tsupport ℝ fun h => hx (ht h)]
   rfl
 have h1 : ∫ x, a x * ∫ y in Ω, DD(g) (y + x) v
     = -∫ x, DD(a) x v * ∫ y in Ω, g (y + x) := by
   rw [swap_avg hvol ha.continuous hac (cont_fd hg v) hB,
     swap_avg hvol (cont_fd ha v) hac' hg.continuous hC, ← integral_neg]
   exact integral_congr_ae (.of_forall fun y => ibp_point ha hac hg v y)
 have i1 : Integrable fun x => DD(a) x v * ∫ y in Ω, g (y + x) :=
   cc_int (cont_fd ha v) hac' (cont_avg hvol hg.continuous hC)
 have i2 : Integrable fun x => DD(a) x v * ∫ y in Ω, g y :=
   cc_int (cont_fd ha v) hac' continuous_const
 have h2 : ∫ x, DD(a) x v * ((∫ y in Ω, g (y + x)) - ∫ y in Ω, g y)
     = ∫ x, DD(a) x v * ∫ y in Ω, g (y + x) := by
   simp only [mul_sub]
   rw [integral_sub i1 i2, integral_mul_const, int_fd_zero ha hac v, zero_mul, sub_zero]
 rw [h1, abs_neg, ← h2]
 exact avg_bound hΩ hvol hd0 hL hg.continuous hC

private lemma exists_eta (d : ℕ) : ∃ a : E d → ℝ, ContDiff ℝ 1 a ∧ HasCompactSupport a ∧
   (∀ x, x ∉ Metric.closedBall (0 : E d) 1 → a x = 0) ∧ ∫ x, a x = 1 := by
 let f : ContDiffBump (0 : E d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
 refine ⟨f.normed volume, ?_, f.hasCompactSupport_normed, fun x hx => ?_, f.integral_normed⟩
 · exact_mod_cast f.contDiff_normed (μ := volume) (n := 1)
 · by_contra h
   have h2 : x ∈ Function.support (f.normed volume) := h
   rw [f.support_normed_eq] at h2
   exact hx (Metric.ball_subset_closedBall h2)

private lemma divergence_eq {φ : E d → E d} (hφ : ContDiff ℝ 1 φ) (y : E d) :
   divergence φ y = ∑ i, DD(fun y => φ y i) y ee(i) := by
 unfold divergence pd
 refine Finset.sum_congr rfl fun i _ => ?_
 have h : HasFDerivAt (fun y => φ y i)
     ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).comp (DD(φ) y)) y :=
   (EuclideanSpace.proj i : E d →L[ℝ] ℝ).hasFDerivAt.comp y
     (hφ.differentiable one_ne_zero y).hasFDerivAt
 rw [h.fderiv]
 rfl

private lemma div_split (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {a : E d → ℝ}
   (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a)
   (ha0 : ∀ x, x ∉ B1 → a x = 0) {L : Fin d → ℝ}
   (hL : ∀ i x, |DD(a) x ee(i)| ≤ L i) {φ : E d → E d}
   (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφ1 : ∀ x, ‖φ x‖ ≤ 1) :
   |∫ x, a x * ∫ y in Ω, divergence φ (y + x)| ≤ (∑ i, L i) * vExc Ω := by
 have hc : ∀ i, ContDiff ℝ 1 fun y => φ y i := fun i => contDiff_euclidean.1 hφ i
 have hcc : ∀ i, HasCompactSupport fun y => φ y i := fun i =>
   hφc.comp_left (g := fun v : E d => v i) rfl
 have hb : ∀ i y, |φ y i| ≤ 1 := fun i y => (PiLp.norm_apply_le (φ y) i).trans (hφ1 y)
 have hB : ∀ i : Fin d, ∃ B, ∀ y, ‖DD(fun y => φ y i) y ee(i)‖ ≤ B := fun i =>
   (cont_fd (hc i) _).bounded_above_of_compact_support ((hcc i).fderiv_apply ℝ _)
 choose B hB using hB
 have h1 : ∀ x, a x * ∫ y in Ω, divergence φ (y + x)
     = ∑ i, a x * ∫ y in Ω, DD(fun y => φ y i) (y + x) ee(i) := by
   intro x
   rw [← Finset.mul_sum, ← integral_finsetSum]
   · simp only [divergence_eq hφ]
   · intro i _
     exact bint hvol (cshift (cont_fd (hc i) _) x) fun y => hB i (y + x)
 have h2 : ∫ x, a x * ∫ y in Ω, divergence φ (y + x)
     = ∑ i, ∫ x, a x * ∫ y in Ω, DD(fun y => φ y i) (y + x) ee(i) := by
   simp only [h1]
   exact integral_finsetSum _ fun i _ => cc_int ha.continuous hac (cont_avg hvol (cont_fd (hc i) _) (hB i))
 rw [h2, Finset.sum_mul]
 refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
 have h3 := term_bound hΩ hvol ha hac ha0 ee(i) (hL i) (hc i) (hcc i) (hb i)
 rwa [mul_one] at h3

/-- The perimeter estimate (4.1) of the paper, for one test field. -/
theorem integral_divergence_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set (E d), MeasurableSet Ω → volume Ω ≠ ⊤ →
    ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ x, ‖φ x‖ ≤ 1) →
    ∀ M : ℝ, (∀ x, |divergence φ x| ≤ M) → ∫ x in Ω, divergence φ x ≤ C * (1 + M) * vExc Ω := by
 obtain ⟨a, ha, hac, ha0, ha1⟩ := exists_eta d
 obtain ⟨S, hS⟩ := ha.continuous.bounded_above_of_compact_support hac
 have hL : ∀ i : Fin d, ∃ L, ∀ x, ‖DD(a) x ee(i)‖ ≤ L := fun i =>
   (cont_fd ha _).bounded_above_of_compact_support (hac.fderiv_apply ℝ _)
 choose L hL using hL
 have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
 have hL0 : 0 ≤ ∑ i, L i := Finset.sum_nonneg fun i _ => (norm_nonneg _).trans (hL i 0)
 refine ⟨S + ∑ i, L i + 1, by linarith, fun Ω hΩ hvol φ hφ hφc hφ1 M hM => ?_⟩
 have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
 have hV := vExc_nonneg Ω
 have hD : Continuous (divergence φ) := by
   have e : divergence φ = fun y => ∑ i, DD(fun y => φ y i) y ee(i) :=
     funext fun y => divergence_eq hφ y
   rw [e]
   exact continuous_finsetSum _ fun i _ => cont_fd (contDiff_euclidean.1 hφ i) _
 have h1 := avg_bound hΩ hvol ha0 hS hD hM
 have h2 := div_split hΩ hvol ha hac ha0 hL hφ hφc hφ1
 have i1 : Integrable fun x => a x * ∫ y in Ω, divergence φ (y + x) :=
   cc_int ha.continuous hac (cont_avg hvol hD hM)
 have i2 : Integrable fun x => a x * ∫ y in Ω, divergence φ y := cc_int ha.continuous hac continuous_const
 have h3 : ∫ x, a x * ((∫ y in Ω, divergence φ (y + x)) - ∫ y in Ω, divergence φ y)
     = (∫ x, a x * ∫ y in Ω, divergence φ (y + x)) - ∫ y in Ω, divergence φ y := by
   simp only [mul_sub]
   rw [integral_sub i1 i2, integral_mul_const, ha1, one_mul]
 rw [h3] at h1
 have h4 := (abs_le.1 h1).1
 have h5 := (abs_le.1 h2).2
 have n1 := mul_nonneg hS0 hV
 have n2 := mul_nonneg (mul_nonneg hL0 hM0) hV
 have n3 := mul_nonneg hM0 hV
 have h6 : ∫ y in Ω, divergence φ y ≤ (∑ i, L i) * vExc Ω + S * M * vExc Ω := by linarith
 refine h6.trans ?_
 nlinarith

end OptimalBalls

end
