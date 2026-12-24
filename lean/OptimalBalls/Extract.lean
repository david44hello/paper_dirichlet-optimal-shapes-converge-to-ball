-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Surface

/-! # Compactness of sets with a modulus of continuity for translations -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

private def mkE (f : Fin d → ℝ) : E d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm f

private lemma mkE_apply (f : Fin d → ℝ) (i : Fin d) : mkE f i = f i := rfl

private lemma abs_apply_le_norm (x : E d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (abs_nonneg (x i))]
  apply Real.sqrt_le_sqrt
  rw [← Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun k : Fin d => ‖x k‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)

private lemma norm_le_of_mem_cube {r : ℝ} (hr : 0 ≤ r) {u : E d} (hu : u ∈ cube d r) :
    ‖u‖ ≤ Real.sqrt d * r := by
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i : Fin d, ‖u i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : Fin d, r ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        have hi : |u i| ≤ r := le_of_lt (hu i)
        nlinarith [abs_nonneg (u i)]
    _ = Real.sqrt ((d : ℝ) * r ^ 2) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ = Real.sqrt d * r := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr]

private lemma continuous_coord (i : Fin d) : Continuous (fun x : E d => x i) := by
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy
  rw [Real.dist_eq]
  calc |y i - x i| = |(y - x) i| := by simp
    _ ≤ ‖y - x‖ := abs_apply_le_norm (y - x) i
    _ < ε := hy

private def dyadicLen (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j

private lemma dyadicLen_pos (j : ℕ) : 0 < dyadicLen j := by
  unfold dyadicLen
  positivity

private def dyadicCube (d : ℕ) (j : ℕ) (z : Fin d → ℤ) : Set (E d) :=
  {x : E d | ∀ i : Fin d, (z i : ℝ) * dyadicLen j ≤ x i ∧ x i < ((z i : ℝ) + 1) * dyadicLen j}

private lemma measurableSet_dyadicCube (j : ℕ) (z : Fin d → ℤ) :
    MeasurableSet (dyadicCube d j z) := by
  have h : dyadicCube d j z =
      ⋂ i : Fin d, (fun x : E d => x i) ⁻¹'
        Ico ((z i : ℝ) * dyadicLen j) (((z i : ℝ) + 1) * dyadicLen j) := by
    ext x
    simp [dyadicCube, mem_Ico]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (continuous_coord i).measurable

private lemma measurableSet_cube (r : ℝ) : MeasurableSet (cube d r) := by
  have h : cube d r = ⋂ i : Fin d, (fun x : E d => x i) ⁻¹' Ioo (-r) r := by
    ext x
    simp [cube, mem_Ioo, abs_lt]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (continuous_coord i).measurable

private lemma dyadicCube_eq_translate (j : ℕ) (z : Fin d → ℤ) :
    dyadicCube d j z = translate (dyadicCube d j 0) (mkE fun i => (z i : ℝ) * dyadicLen j) := by
  ext x
  constructor
  · intro h i
    have hi := h i
    have hsub : (x - mkE (fun k => (z k : ℝ) * dyadicLen j)) i = x i - (z i : ℝ) * dyadicLen j := by
      simp [mkE_apply]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul]
    rw [hsub]
    constructor <;> linarith
  · intro h i
    have hi := h i
    have hsub : (x - mkE (fun k => (z k : ℝ) * dyadicLen j)) i = x i - (z i : ℝ) * dyadicLen j := by
      simp [mkE_apply]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul] at hi
    rw [hsub] at hi
    constructor <;> linarith

private lemma volume_translate (A : Set (E d)) (y : E d) : volume (translate A y) = volume A := by
  have h : translate A y = (fun x => x + (-y)) ⁻¹' A := by
    ext x
    change x - y ∈ A ↔ x + (-y) ∈ A
    rw [sub_eq_add_neg]
  rw [h, measure_preimage_add_right]

private lemma volume_dyadicCube (j : ℕ) (z : Fin d → ℤ) :
    volume (dyadicCube d j z) = volume (dyadicCube d j 0) := by
  rw [dyadicCube_eq_translate, volume_translate]

private lemma volume_dyadicCube_zero_pos (j : ℕ) : 0 < volume (dyadicCube d j 0) := by
  let c : E d := mkE (fun _ => dyadicLen j / 2)
  have hsub : Metric.ball c (dyadicLen j / 2) ⊆ dyadicCube d j 0 := by
    intro x hx i
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hle : |x i - dyadicLen j / 2| < dyadicLen j / 2 := by
      calc |x i - dyadicLen j / 2| = |(x - c) i| := by simp [c, mkE_apply]
        _ ≤ ‖x - c‖ := abs_apply_le_norm (x - c) i
        _ < dyadicLen j / 2 := hx
    rw [abs_lt] at hle
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul]
    constructor <;> linarith
  have hpos : 0 < volume (Metric.ball c (dyadicLen j / 2)) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (half_pos (dyadicLen_pos j)))
  exact lt_of_lt_of_le hpos (measure_mono hsub)

private lemma volume_dyadicCube_zero_lt_top (j : ℕ) : volume (dyadicCube d j 0) < ⊤ := by
  have hsub : dyadicCube d j 0 ⊆ Metric.closedBall (0 : E d) (Real.sqrt d * dyadicLen j) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine norm_le_of_mem_cube (le_of_lt (dyadicLen_pos j)) fun i => ?_
    have hi := hx i
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul] at hi
    rw [abs_lt]
    constructor <;> linarith [dyadicLen_pos j]
  exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top

private lemma volume_real_dyadicCube_zero_pos (j : ℕ) : 0 < volume.real (dyadicCube d j 0) :=
  ENNReal.toReal_pos (ne_of_gt (volume_dyadicCube_zero_pos j))
    (ne_of_lt (volume_dyadicCube_zero_lt_top j))

private lemma pairwiseDisjoint_dyadicCube (j : ℕ) :
    Pairwise (Function.onFun Disjoint (dyadicCube d j)) := by
  intro z₁ z₂ hne
  change Disjoint (dyadicCube d j z₁) (dyadicCube d j z₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  rcases hx₁ i with ⟨h1l, h1u⟩
  rcases hx₂ i with ⟨h2l, h2u⟩
  have hpos := dyadicLen_pos j
  have hlt1 : (z₁ i : ℝ) < (z₂ i : ℝ) + 1 := by nlinarith
  have hlt2 : (z₂ i : ℝ) < (z₁ i : ℝ) + 1 := by nlinarith
  have hi1 : z₁ i < z₂ i + 1 := by exact_mod_cast hlt1
  have hi2 : z₂ i < z₁ i + 1 := by exact_mod_cast hlt2
  omega

private def coveringCubes (d : ℕ) (j : ℕ) (r : ℝ) : Finset (Fin d → ℤ) :=
  let N : ℤ := ⌈max r 0 / dyadicLen j⌉ + 1
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-N) N)

private lemma ball_subset_coveringCubes (j : ℕ) (r : ℝ) :
    Metric.ball (0 : E d) r ⊆ ⋃ z ∈ coveringCubes d j r, dyadicCube d j z := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  let z : Fin d → ℤ := fun i => ⌊x i / dyadicLen j⌋
  refine Set.mem_iUnion₂.mpr ⟨z, ?_, ?_⟩
  · simp only [coveringCubes, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hpos := dyadicLen_pos j
    have habs : |x i| < max r 0 :=
      lt_of_le_of_lt (abs_apply_le_norm x i) (lt_of_lt_of_le hx (le_max_left r 0))
    have hdiv : |x i / dyadicLen j| < max r 0 / dyadicLen j := by
      rw [abs_div, abs_of_pos hpos]
      exact div_lt_div_of_pos_right habs hpos
    rw [abs_lt] at hdiv
    have hceil : max r 0 / dyadicLen j ≤ (⌈max r 0 / dyadicLen j⌉ : ℝ) := Int.le_ceil _
    constructor
    · rw [Int.le_floor]
      push_cast
      linarith
    · have hlt : (⌊x i / dyadicLen j⌋ : ℝ) ≤ (⌈max r 0 / dyadicLen j⌉ + 1 : ℤ) := by
        have hfl := Int.floor_le (x i / dyadicLen j)
        push_cast
        linarith
      exact_mod_cast hlt
  · intro i
    have hpos := dyadicLen_pos j
    have h1 : (z i : ℝ) ≤ x i / dyadicLen j := Int.floor_le _
    have h2 : x i / dyadicLen j < (z i : ℝ) + 1 := Int.lt_floor_add_one _
    constructor
    · exact (le_div_iff₀ hpos).mp h1
    · exact (div_lt_iff₀ hpos).mp h2

private lemma volume_cube_dyadicLen_le (j : ℕ) :
    volume (cube d (dyadicLen j)) ≤ (2 : ℝ≥0∞) ^ d * volume (dyadicCube d j 0) := by
  have hsub : cube d (dyadicLen j) ⊆
      ⋃ b ∈ (Finset.univ : Finset (Fin d → Bool)),
        dyadicCube d j (fun i => if b i then 0 else -1) := by
    intro u hu
    classical
    refine Set.mem_iUnion₂.mpr
      ⟨fun i => if 0 ≤ u i then true else false, Finset.mem_univ _, fun i => ?_⟩
    have hi : -dyadicLen j < u i ∧ u i < dyadicLen j := abs_lt.mp (hu i)
    by_cases h0 : 0 ≤ u i
    · simp [h0, hi.2]
    · simp [h0]
      exact ⟨le_of_lt hi.1, lt_of_not_ge h0⟩
  calc volume (cube d (dyadicLen j))
      ≤ volume (⋃ b ∈ (Finset.univ : Finset (Fin d → Bool)),
          dyadicCube d j (fun i => if b i then 0 else -1)) := measure_mono hsub
    _ ≤ ∑ b ∈ (Finset.univ : Finset (Fin d → Bool)),
          volume (dyadicCube d j (fun i => if b i then 0 else -1)) := measure_biUnion_finset_le _ _
    _ = ∑ _b ∈ (Finset.univ : Finset (Fin d → Bool)), volume (dyadicCube d j 0) :=
          Finset.sum_congr rfl fun b _ => volume_dyadicCube j _
    _ = (2 : ℝ≥0∞) ^ d * volume (dyadicCube d j 0) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private def avg (A : Set (E d)) (j : ℕ) (z : Fin d → ℤ) : ℝ :=
  volume.real (A ∩ dyadicCube d j z) / volume.real (dyadicCube d j 0)

private def ind (A : Set (E d)) (x : E d) : ℝ :=
  A.indicator (fun _ => (1 : ℝ)) x

private lemma avg_mem_Icc (A : Set (E d)) (j : ℕ) (z : Fin d → ℤ) :
    avg A j z ∈ Icc (0 : ℝ) 1 := by
  have hvpos : 0 < volume.real (dyadicCube d j 0) := volume_real_dyadicCube_zero_pos j
  constructor
  · exact div_nonneg ENNReal.toReal_nonneg (le_of_lt hvpos)
  · rw [avg, div_le_one hvpos]
    have hfin : volume (dyadicCube d j z) ≠ ⊤ := by
      rw [volume_dyadicCube]
      exact ne_of_lt (volume_dyadicCube_zero_lt_top j)
    change (volume (A ∩ dyadicCube d j z)).toReal ≤ (volume (dyadicCube d j 0)).toReal
    rw [← volume_dyadicCube j z]
    exact ENNReal.toReal_mono hfin (measure_mono inter_subset_right)

private lemma measurable_ofReal_abs_ind_sub {A : Set (E d)} (hA : MeasurableSet A) (c : ℝ) :
    Measurable (fun x : E d => ENNReal.ofReal |ind A x - c|) := by
  have hind : Measurable (ind A) := measurable_const.indicator hA
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hind.sub measurable_const))

private lemma ofReal_abs_ind_sub_avg {A : Set (E d)} (hA : MeasurableSet A) (j : ℕ)
    (z : Fin d → ℤ) (x : E d) :
    ENNReal.ofReal |ind A x - avg A j z| =
      (volume (dyadicCube d j 0))⁻¹ *
        ∫⁻ y in dyadicCube d j z, (symmDiff A (translate A (x - y))).indicator 1 x := by
  have hWvol : volume (dyadicCube d j z) = volume (dyadicCube d j 0) := volume_dyadicCube j z
  have h0_fin : volume (dyadicCube d j 0) ≠ ⊤ := ne_of_lt (volume_dyadicCube_zero_lt_top j)
  have hW_lt : volume (dyadicCube d j z) < ⊤ := by
    rw [hWvol]
    exact volume_dyadicCube_zero_lt_top j
  have hinter_fin : volume (A ∩ dyadicCube d j z) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) hW_lt)
  have hdiff_fin : volume (dyadicCube d j z \ A) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono diff_subset) hW_lt)
  have hsplit : volume (A ∩ dyadicCube d j z) + volume (dyadicCube d j z \ A) =
      volume (dyadicCube d j 0) := by
    rw [inter_comm A, measure_inter_add_diff (dyadicCube d j z) hA, hWvol]
  have hsplit_real : volume.real (A ∩ dyadicCube d j z) + volume.real (dyadicCube d j z \ A) =
      volume.real (dyadicCube d j 0) := by
    change (volume (A ∩ dyadicCube d j z)).toReal + (volume (dyadicCube d j z \ A)).toReal =
      (volume (dyadicCube d j 0)).toReal
    rw [← ENNReal.toReal_add hinter_fin hdiff_fin, hsplit]
  by_cases hx : x ∈ A
  · have h1 : |ind A x - avg A j z| =
        volume.real (dyadicCube d j z \ A) / volume.real (dyadicCube d j 0) := by
      rw [show ind A x = 1 by simp [ind, hx],
          abs_of_nonneg (sub_nonneg.mpr (avg_mem_Icc A j z).2)]
      unfold avg
      have hvne : volume.real (dyadicCube d j 0) ≠ 0 := ne_of_gt (volume_real_dyadicCube_zero_pos j)
      field_simp
      linarith
    have h2 : ENNReal.ofReal (volume.real (dyadicCube d j z \ A) / volume.real (dyadicCube d j 0)) =
        (volume (dyadicCube d j 0))⁻¹ * volume (dyadicCube d j z \ A) := by
      have hvpos : 0 < (volume (dyadicCube d j 0)).toReal := volume_real_dyadicCube_zero_pos j
      change ENNReal.ofReal
        ((volume (dyadicCube d j z \ A)).toReal / (volume (dyadicCube d j 0)).toReal) = _
      rw [div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_inv_of_pos hvpos,
          ENNReal.ofReal_toReal hdiff_fin, ENNReal.ofReal_toReal h0_fin, mul_comm]
    have h3 : ∀ y : E d,
        (symmDiff A (translate A (x - y))).indicator (1 : E d → ℝ≥0∞) x =
          Aᶜ.indicator (1 : E d → ℝ≥0∞) y := by
      intro y
      have hiff : x ∈ symmDiff A (translate A (x - y)) ↔ y ∈ Aᶜ := by
        rw [mem_symmDiff, mem_compl_iff]
        have htr : x ∈ translate A (x - y) ↔ y ∈ A := by
          change x - (x - y) ∈ A ↔ y ∈ A
          rw [sub_sub_cancel]
        rw [htr]
        tauto
      by_cases hy : y ∈ Aᶜ
      · simp [hy, hiff.mpr hy]
      · simp [hy, mt hiff.mp hy]
    rw [h1, h2, lintegral_congr h3, lintegral_indicator_one hA.compl,
        Measure.restrict_apply hA.compl, inter_comm, ← diff_eq]
  · have h1 : |ind A x - avg A j z| =
        volume.real (A ∩ dyadicCube d j z) / volume.real (dyadicCube d j 0) := by
      rw [show ind A x = 0 by simp [ind, hx], zero_sub, abs_neg,
          abs_of_nonneg (avg_mem_Icc A j z).1]
      rfl
    have h2 : ENNReal.ofReal (volume.real (A ∩ dyadicCube d j z) / volume.real (dyadicCube d j 0)) =
        (volume (dyadicCube d j 0))⁻¹ * volume (A ∩ dyadicCube d j z) := by
      have hvpos : 0 < (volume (dyadicCube d j 0)).toReal := volume_real_dyadicCube_zero_pos j
      change ENNReal.ofReal
        ((volume (A ∩ dyadicCube d j z)).toReal / (volume (dyadicCube d j 0)).toReal) = _
      rw [div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_inv_of_pos hvpos,
          ENNReal.ofReal_toReal hinter_fin, ENNReal.ofReal_toReal h0_fin, mul_comm]
    have h3 : ∀ y : E d,
        (symmDiff A (translate A (x - y))).indicator (1 : E d → ℝ≥0∞) x =
          A.indicator (1 : E d → ℝ≥0∞) y := by
      intro y
      have hiff : x ∈ symmDiff A (translate A (x - y)) ↔ y ∈ A := by
        rw [mem_symmDiff]
        have htr : x ∈ translate A (x - y) ↔ y ∈ A := by
          change x - (x - y) ∈ A ↔ y ∈ A
          rw [sub_sub_cancel]
        rw [htr]
        tauto
      by_cases hy : y ∈ A
      · simp [hy, hiff.mpr hy]
      · simp [hy, mt hiff.mp hy]
    rw [h1, h2, lintegral_congr h3, lintegral_indicator_one hA, Measure.restrict_apply hA]

private lemma sum_cube_approx_le {A : Set (E d)} (hA : MeasurableSet A) (hAvol : volume A ≠ ⊤)
    (j : ℕ) (S : Finset (Fin d → ℤ)) {M : ℝ}
    (hbound : ∀ u ∈ cube d (dyadicLen j), volume.real (symmDiff A (translate A u)) ≤ M) :
    ∑ z ∈ S, ∫⁻ x in dyadicCube d j z, ENNReal.ofReal |ind A x - avg A j z| ≤
      (2 : ℝ≥0∞) ^ d * ENNReal.ofReal M := by
  have hinner : ∀ z ∈ S,
      ∫⁻ x in dyadicCube d j z, ENNReal.ofReal |ind A x - avg A j z| ≤
        (volume (dyadicCube d j 0))⁻¹ *
          ∫⁻ x in dyadicCube d j z,
            ∫⁻ u in cube d (dyadicLen j), (symmDiff A (translate A u)).indicator 1 x := by
    intro z _
    have hinv_ne : (volume (dyadicCube d j 0))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ne_of_gt (volume_dyadicCube_zero_pos j))
    have hle :
        ∫⁻ x in dyadicCube d j z,
          ∫⁻ y in dyadicCube d j z, (symmDiff A (translate A (x - y))).indicator 1 x ≤
        ∫⁻ x in dyadicCube d j z,
          ∫⁻ u in cube d (dyadicLen j), (symmDiff A (translate A u)).indicator 1 x := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_dyadicCube j z)] with x hx
      let f : E d → ℝ≥0∞ := fun u => (symmDiff A (translate A u)).indicator 1 x
      change ∫⁻ y in dyadicCube d j z, f (x - y) ≤ ∫⁻ u in cube d (dyadicLen j), f u
      rw [← lintegral_indicator (measurableSet_dyadicCube j z),
          ← lintegral_indicator (measurableSet_cube (dyadicLen j))]
      calc ∫⁻ y, (dyadicCube d j z).indicator (fun y => f (x - y)) y
          ≤ ∫⁻ y, (cube d (dyadicLen j)).indicator f (x - y) := by
              refine lintegral_mono fun y => ?_
              by_cases hy : y ∈ dyadicCube d j z
              · have hxy : x - y ∈ cube d (dyadicLen j) := by
                  intro i
                  rcases hx i with ⟨hx1, hx2⟩
                  rcases hy i with ⟨hy1, hy2⟩
                  have hsub : (x - y) i = x i - y i := by simp
                  rw [hsub, abs_lt]
                  constructor <;> linarith
                simp [hy, hxy]
              · simp [hy]
        _ = ∫⁻ u, (cube d (dyadicLen j)).indicator f u := by
              let g : E d → ℝ≥0∞ := (cube d (dyadicLen j)).indicator f
              change ∫⁻ y, g (x - y) = ∫⁻ u, g u
              rw [lintegral_sub_left_eq_self]
    calc ∫⁻ x in dyadicCube d j z, ENNReal.ofReal |ind A x - avg A j z|
        = ∫⁻ x in dyadicCube d j z,
            (volume (dyadicCube d j 0))⁻¹ *
              ∫⁻ y in dyadicCube d j z, (symmDiff A (translate A (x - y))).indicator 1 x :=
            lintegral_congr fun x => ofReal_abs_ind_sub_avg hA j z x
      _ = (volume (dyadicCube d j 0))⁻¹ *
            ∫⁻ x in dyadicCube d j z,
              ∫⁻ y in dyadicCube d j z, (symmDiff A (translate A (x - y))).indicator 1 x :=
            lintegral_const_mul' _ _ hinv_ne
      _ ≤ (volume (dyadicCube d j 0))⁻¹ *
            ∫⁻ x in dyadicCube d j z,
              ∫⁻ u in cube d (dyadicLen j), (symmDiff A (translate A u)).indicator 1 x := by
            gcongr
  have hmeas_prod : Measurable (Function.uncurry fun x u : E d =>
      (symmDiff A (translate A u)).indicator (1 : E d → ℝ≥0∞) x) := by
    let D : Set (E d × E d) :=
      (Prod.fst ⁻¹' A ∩ (fun p : E d × E d => p.1 - p.2) ⁻¹' Aᶜ) ∪
      ((fun p : E d × E d => p.1 - p.2) ⁻¹' A ∩ Prod.fst ⁻¹' Aᶜ)
    have hD : MeasurableSet D :=
      ((hA.preimage measurable_fst).inter (hA.compl.preimage (measurable_fst.sub measurable_snd))).union
        ((hA.preimage (measurable_fst.sub measurable_snd)).inter (hA.compl.preimage measurable_fst))
    have heq : (Function.uncurry fun x u : E d =>
        (symmDiff A (translate A u)).indicator (1 : E d → ℝ≥0∞) x) =
        D.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext ⟨x, u⟩
      by_cases hx : x ∈ symmDiff A (translate A u)
      · have hxD : (x, u) ∈ D := by
          rw [mem_symmDiff] at hx
          simpa [D, translate] using hx
        simp [hx, hxD]
      · have hxD : (x, u) ∉ D := by
          intro h
          apply hx
          rw [mem_symmDiff]
          simpa [D, translate] using h
        simp [hx, hxD]
    rw [heq]
    exact measurable_const.indicator hD
  have hsum_eq :
      ∑ z ∈ S, ∫⁻ x in dyadicCube d j z,
        ∫⁻ u in cube d (dyadicLen j), (symmDiff A (translate A u)).indicator 1 x =
      ∫⁻ x in ⋃ z ∈ S, dyadicCube d j z,
        ∫⁻ u in cube d (dyadicLen j), (symmDiff A (translate A u)).indicator 1 x := by
    symm
    exact lintegral_biUnion_finset ((pairwiseDisjoint_dyadicCube j).set_pairwise _)
      (fun z _ => measurableSet_dyadicCube j z) _
  have hdouble :
      ∫⁻ x in ⋃ z ∈ S, dyadicCube d j z,
        ∫⁻ u in cube d (dyadicLen j), (symmDiff A (translate A u)).indicator 1 x ≤
      ENNReal.ofReal M * volume (cube d (dyadicLen j)) := by
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    calc ∫⁻ u in cube d (dyadicLen j),
           ∫⁻ x in ⋃ z ∈ S, dyadicCube d j z, (symmDiff A (translate A u)).indicator 1 x
        ≤ ∫⁻ u in cube d (dyadicLen j), ENNReal.ofReal M := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (measurableSet_cube (dyadicLen j))] with u hu
          calc ∫⁻ x in ⋃ z ∈ S, dyadicCube d j z, (symmDiff A (translate A u)).indicator 1 x
              ≤ ∫⁻ x, (symmDiff A (translate A u)).indicator 1 x := setLIntegral_le_lintegral _ _
            _ = volume (symmDiff A (translate A u)) :=
                  lintegral_indicator_one
                    (hA.symmDiff (hA.preimage (measurable_id.sub measurable_const)))
            _ ≤ ENNReal.ofReal M := by
                  have hsub : symmDiff A (translate A u) ⊆ A ∪ translate A u := by
                    intro x hx
                    rw [mem_symmDiff] at hx
                    tauto
                  have hlt : volume (A ∪ translate A u) < ⊤ :=
                    lt_of_le_of_lt (measure_union_le A (translate A u))
                      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hAvol, by
                        rw [volume_translate]; exact lt_top_iff_ne_top.mpr hAvol⟩)
                  have hfin : volume (symmDiff A (translate A u)) ≠ ⊤ :=
                    ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hlt)
                  rw [← ENNReal.ofReal_toReal hfin]
                  exact ENNReal.ofReal_le_ofReal (hbound u hu)
      _ = ENNReal.ofReal M * volume (cube d (dyadicLen j)) := by rw [setLIntegral_const]
  calc ∑ z ∈ S, ∫⁻ x in dyadicCube d j z, ENNReal.ofReal |ind A x - avg A j z|
      ≤ ∑ z ∈ S, (volume (dyadicCube d j 0))⁻¹ *
          ∫⁻ x in dyadicCube d j z,
            ∫⁻ u in cube d (dyadicLen j), (symmDiff A (translate A u)).indicator 1 x :=
        Finset.sum_le_sum hinner
    _ = (volume (dyadicCube d j 0))⁻¹ *
          ∑ z ∈ S, ∫⁻ x in dyadicCube d j z,
            ∫⁻ u in cube d (dyadicLen j), (symmDiff A (translate A u)).indicator 1 x := by
        rw [← Finset.mul_sum]
    _ = (volume (dyadicCube d j 0))⁻¹ *
          ∫⁻ x in ⋃ z ∈ S, dyadicCube d j z,
            ∫⁻ u in cube d (dyadicLen j), (symmDiff A (translate A u)).indicator 1 x := by
        rw [hsum_eq]
    _ ≤ (volume (dyadicCube d j 0))⁻¹ * (ENNReal.ofReal M * volume (cube d (dyadicLen j))) := by
        gcongr
    _ ≤ (volume (dyadicCube d j 0))⁻¹ *
          (ENNReal.ofReal M * ((2 : ℝ≥0∞) ^ d * volume (dyadicCube d j 0))) := by
        gcongr
        exact volume_cube_dyadicLen_le j
    _ = (volume (dyadicCube d j 0))⁻¹ * volume (dyadicCube d j 0) *
          ((2 : ℝ≥0∞) ^ d * ENNReal.ofReal M) := by ac_rfl
    _ = (2 : ℝ≥0∞) ^ d * ENNReal.ofReal M := by
        rw [ENNReal.inv_mul_cancel (ne_of_gt (volume_dyadicCube_zero_pos j))
          (ne_of_lt (volume_dyadicCube_zero_lt_top j)), one_mul]

private lemma volume_symmDiff_inter_dyadicCube_le {A B : Set (E d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (j : ℕ) (z : Fin d → ℤ) :
    volume (symmDiff A B ∩ dyadicCube d j z) ≤
      (∫⁻ x in dyadicCube d j z, ENNReal.ofReal |ind A x - avg A j z|) +
      volume (dyadicCube d j 0) * ENNReal.ofReal |avg A j z - avg B j z| +
      (∫⁻ x in dyadicCube d j z, ENNReal.ofReal |ind B x - avg B j z|) := by
  have hind_eq :
      (fun x : E d => ENNReal.ofReal |ind A x - ind B x|) = (symmDiff A B).indicator 1 := by
    ext x
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
      simp [ind, mem_symmDiff, hxA, hxB]
  calc volume (symmDiff A B ∩ dyadicCube d j z)
      = volume.restrict (dyadicCube d j z) (symmDiff A B) :=
        (Measure.restrict_apply (hA.symmDiff hB)).symm
    _ = ∫⁻ x in dyadicCube d j z, (symmDiff A B).indicator 1 x :=
        (lintegral_indicator_one (hA.symmDiff hB)).symm
    _ = ∫⁻ x in dyadicCube d j z, ENNReal.ofReal |ind A x - ind B x| := by rw [hind_eq]
    _ ≤ ∫⁻ x in dyadicCube d j z,
          (ENNReal.ofReal |ind A x - avg A j z| +
           ENNReal.ofReal |avg A j z - avg B j z| +
           ENNReal.ofReal |ind B x - avg B j z|) := by
        refine lintegral_mono fun x => ?_
        have htri : |ind A x - ind B x| ≤
            |ind A x - avg A j z| + |avg A j z - avg B j z| + |ind B x - avg B j z| := by
          calc |ind A x - ind B x|
              ≤ |ind A x - avg A j z| + |avg A j z - ind B x| := abs_sub_le _ _ _
            _ ≤ |ind A x - avg A j z| + (|avg A j z - avg B j z| + |avg B j z - ind B x|) := by
                gcongr
                exact abs_sub_le _ _ _
            _ = |ind A x - avg A j z| + |avg A j z - avg B j z| + |ind B x - avg B j z| := by
                rw [abs_sub_comm (avg B j z) (ind B x)]
                ring
        calc ENNReal.ofReal |ind A x - ind B x|
            ≤ ENNReal.ofReal
                (|ind A x - avg A j z| + |avg A j z - avg B j z| + |ind B x - avg B j z|) :=
              ENNReal.ofReal_le_ofReal htri
          _ = ENNReal.ofReal |ind A x - avg A j z| + ENNReal.ofReal |avg A j z - avg B j z| +
              ENNReal.ofReal |ind B x - avg B j z| := by
              rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
                  ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    _ = (∫⁻ x in dyadicCube d j z, ENNReal.ofReal |ind A x - avg A j z|) +
        volume (dyadicCube d j 0) * ENNReal.ofReal |avg A j z - avg B j z| +
        (∫⁻ x in dyadicCube d j z, ENNReal.ofReal |ind B x - avg B j z|) := by
        have hm : Measurable (fun x : E d =>
            ENNReal.ofReal |ind A x - avg A j z| + ENNReal.ofReal |avg A j z - avg B j z|) :=
          (measurable_ofReal_abs_ind_sub hA _).add measurable_const
        rw [lintegral_add_left hm,
            lintegral_add_left (measurable_ofReal_abs_ind_sub hA _),
            setLIntegral_const, volume_dyadicCube, mul_comm (ENNReal.ofReal |avg A j z - avg B j z|)]

private lemma symmDiff_limsup_subset {α : Type*} {G : ℕ → Set α} (n : ℕ) :
    symmDiff (G n) (⋂ N : ℕ, ⋃ m : ℕ, G (N + m)) ⊆
      ⋃ m : ℕ, symmDiff (G (n + m)) (G (n + m + 1)) := by
  intro x hx
  by_contra h
  simp only [mem_iUnion, not_exists] at h
  have hiff : ∀ m : ℕ, x ∈ G (n + m) ↔ x ∈ G n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : x ∈ G (n + m) ↔ x ∈ G (n + m + 1) := by
        have := h m
        rw [mem_symmDiff] at this
        tauto
      exact hm.symm.trans ih
  have hxA : x ∈ ⋂ N : ℕ, ⋃ m : ℕ, G (N + m) ↔ x ∈ G n := by
    constructor
    · intro hA
      simp only [mem_iInter, mem_iUnion] at hA
      obtain ⟨m, hm⟩ := hA n
      exact (hiff m).mp hm
    · intro hxn
      simp only [mem_iInter, mem_iUnion]
      intro N
      refine ⟨n, ?_⟩
      rw [add_comm N n]
      exact (hiff N).mpr hxn
  rw [mem_symmDiff] at hx
  tauto

/-- Sets of bounded volume whose translations are uniformly controlled have a subsequence that converges in `L¹_loc`. -/
theorem exists_subseq_tendstoL1loc {En : ℕ → Set (E d)} (hmeas : ∀ n, MeasurableSet (En n)) {C₀ : ℝ}
    (hvol : ∀ n, volume (En n) ≤ ENNReal.ofReal C₀) {C : ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hmod : ∀ n z, volume.real (symmDiff (En n) (translate (En n) z)) ≤ C * (‖z‖ + δ n)) :
    ∃ (φ : ℕ → ℕ) (A : Set (E d)), StrictMono φ ∧ MeasurableSet A ∧ TendstoL1loc (fun n => En (φ n)) A := by
  let a : ℕ → (ℕ × (Fin d → ℤ)) → Icc (0 : ℝ) 1 :=
    fun n p => ⟨avg (En n) p.1 p.2, avg_mem_Icc (En n) p.1 p.2⟩
  have hsc : IsSeqCompact (univ : Set ((ℕ × (Fin d → ℤ)) → Icc (0 : ℝ) 1)) :=
    isCompact_univ.isSeqCompact
  obtain ⟨L, -, φ, hφ, hlim⟩ := hsc fun n => mem_univ (a n)
  have hL : ∀ j z, Tendsto (fun n => avg (En (φ n)) j z) atTop (𝓝 (L (j, z) : ℝ)) := by
    intro j z
    have hp : Tendsto (fun n => a (φ n) (j, z)) atTop (𝓝 (L (j, z))) :=
      (tendsto_pi_nhds.mp hlim) (j, z)
    exact (continuous_subtype_val.tendsto (L (j, z))).comp hp
  have hCauchy : ∀ (r : ℝ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m →
        volume (symmDiff (En (φ n)) (En (φ m)) ∩ Metric.ball 0 r) ≤ ENNReal.ofReal ε := by
    intro r ε hε
    have hj_tendsto :
        Tendsto (fun j : ℕ => (2 : ℝ) ^ d * |C| * (Real.sqrt d * dyadicLen j)) atTop (𝓝 0) := by
      have h0 : Tendsto dyadicLen atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h0.const_mul (Real.sqrt d)).const_mul ((2 : ℝ) ^ d * |C|)
    obtain ⟨j, hj⟩ :=
      (hj_tendsto.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 6))).exists
    have hδ_tendsto : Tendsto (fun n : ℕ => (2 : ℝ) ^ d * |C| * |δ (φ n)|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => |δ (φ n)|) atTop (𝓝 0) := by
        have h := (continuous_abs.tendsto (0 : ℝ)).comp (hδ.comp hφ.tendsto_atTop)
        rw [abs_zero] at h
        exact h
      have h2 := h1.const_mul ((2 : ℝ) ^ d * |C|)
      rw [mul_zero] at h2
      exact h2
    have hN₁_ev : ∀ᶠ n in atTop, (2 : ℝ) ^ d * |C| * |δ (φ n)| < ε / 6 :=
      hδ_tendsto.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 6))
    rw [Filter.eventually_atTop] at hN₁_ev
    obtain ⟨N₁, hN₁⟩ := hN₁_ev
    let S := coveringCubes d j r
    let v := volume.real (dyadicCube d j 0)
    have hvpos : 0 < v := volume_real_dyadicCube_zero_pos j
    let η : ℝ := (ε / 3) / (2 * v * ((S.card : ℝ) + 1))
    have hη : 0 < η := by positivity
    have hconv_z : ∀ z : Fin d → ℤ,
        ∃ Nz : ℕ, ∀ n ≥ Nz, |avg (En (φ n)) j z - (L (j, z) : ℝ)| < η := fun z => by
      simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp (hL j z)) η hη
    choose Nz hNz using hconv_z
    let N₂ : ℕ := S.sup Nz
    refine ⟨max N₁ N₂, fun n m hn hm => ?_⟩
    have happrox : ∀ k, N₁ ≤ k →
        ∑ z ∈ S, ∫⁻ x in dyadicCube d j z, ENNReal.ofReal |ind (En (φ k)) x - avg (En (φ k)) j z| ≤
          ENNReal.ofReal (ε / 3) := by
      intro k hk
      have hkfin : volume (En (φ k)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (hvol (φ k)) ENNReal.ofReal_lt_top)
      have hbd : ∀ u ∈ cube d (dyadicLen j),
          volume.real (symmDiff (En (φ k)) (translate (En (φ k)) u)) ≤
            |C| * (Real.sqrt d * dyadicLen j + |δ (φ k)|) := by
        intro u hu
        have hu_norm : ‖u‖ ≤ Real.sqrt d * dyadicLen j :=
          norm_le_of_mem_cube (le_of_lt (dyadicLen_pos j)) hu
        have h1 : C * ‖u‖ ≤ |C| * ‖u‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg u)
        have h2 : C * δ (φ k) ≤ |C| * |δ (φ k)| := by
          calc C * δ (φ k) ≤ |C * δ (φ k)| := le_abs_self _
            _ = |C| * |δ (φ k)| := abs_mul C (δ (φ k))
        have h3 : |C| * ‖u‖ ≤ |C| * (Real.sqrt d * dyadicLen j) :=
          mul_le_mul_of_nonneg_left hu_norm (abs_nonneg C)
        calc volume.real (symmDiff (En (φ k)) (translate (En (φ k)) u))
            ≤ C * (‖u‖ + δ (φ k)) := hmod (φ k) u
          _ ≤ |C| * (Real.sqrt d * dyadicLen j + |δ (φ k)|) := by linarith
      have h2pow : (2 : ℝ≥0∞) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) := by
        rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      calc ∑ z ∈ S,
             ∫⁻ x in dyadicCube d j z, ENNReal.ofReal |ind (En (φ k)) x - avg (En (φ k)) j z|
          ≤ (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (|C| * (Real.sqrt d * dyadicLen j + |δ (φ k)|)) :=
            sum_cube_approx_le (hmeas (φ k)) hkfin j S hbd
        _ = ENNReal.ofReal ((2 : ℝ) ^ d * (|C| * (Real.sqrt d * dyadicLen j + |δ (φ k)|))) := by
            rw [h2pow, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (ε / 3) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hk' := hN₁ k hk
            linarith
    have hmid :
        ∑ z ∈ S, volume (dyadicCube d j 0) *
          ENNReal.ofReal |avg (En (φ n)) j z - avg (En (φ m)) j z| ≤
          ENNReal.ofReal (ε / 3) := by
      have hv_eq : volume (dyadicCube d j 0) = ENNReal.ofReal v :=
        (ENNReal.ofReal_toReal (ne_of_lt (volume_dyadicCube_zero_lt_top j))).symm
      have hterm : ∀ z ∈ S,
          volume (dyadicCube d j 0) * ENNReal.ofReal |avg (En (φ n)) j z - avg (En (φ m)) j z| ≤
            ENNReal.ofReal ((ε / 3) / ((S.card : ℝ) + 1)) := by
        intro z hz
        have hzn : |avg (En (φ n)) j z - (L (j, z) : ℝ)| < η :=
          hNz z n (le_trans (Finset.le_sup (f := Nz) hz) (le_trans (le_max_right N₁ N₂) hn))
        have hzm : |avg (En (φ m)) j z - (L (j, z) : ℝ)| < η :=
          hNz z m (le_trans (Finset.le_sup (f := Nz) hz) (le_trans (le_max_right N₁ N₂) hm))
        have hdiff : |avg (En (φ n)) j z - avg (En (φ m)) j z| ≤ 2 * η := by
          calc |avg (En (φ n)) j z - avg (En (φ m)) j z|
              ≤ |avg (En (φ n)) j z - (L (j, z) : ℝ)| + |(L (j, z) : ℝ) - avg (En (φ m)) j z| :=
                abs_sub_le _ _ _
            _ = |avg (En (φ n)) j z - (L (j, z) : ℝ)| + |avg (En (φ m)) j z - (L (j, z) : ℝ)| := by
                rw [abs_sub_comm (L (j, z) : ℝ) (avg (En (φ m)) j z)]
            _ ≤ 2 * η := by linarith
        rw [hv_eq, ← ENNReal.ofReal_mul (le_of_lt hvpos)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul : v * (2 * η) = (ε / 3) / ((S.card : ℝ) + 1) := by
          dsimp [η]
          have hv0 : v ≠ 0 := ne_of_gt hvpos
          have hS0 : (S.card : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        calc v * |avg (En (φ n)) j z - avg (En (φ m)) j z|
            ≤ v * (2 * η) := mul_le_mul_of_nonneg_left hdiff (le_of_lt hvpos)
          _ = (ε / 3) / ((S.card : ℝ) + 1) := hmul
      calc ∑ z ∈ S, volume (dyadicCube d j 0) *
             ENNReal.ofReal |avg (En (φ n)) j z - avg (En (φ m)) j z|
          ≤ ∑ _z ∈ S, ENNReal.ofReal ((ε / 3) / ((S.card : ℝ) + 1)) := Finset.sum_le_sum hterm
        _ = (S.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 3) / ((S.card : ℝ) + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((S.card : ℝ) * ((ε / 3) / ((S.card : ℝ) + 1))) := by
              rw [← ENNReal.ofReal_natCast S.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (ε / 3) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hpos1 : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
              rw [mul_div_assoc', div_le_iff₀ hpos1]
              nlinarith
    have hsub : symmDiff (En (φ n)) (En (φ m)) ∩ Metric.ball (0 : E d) r ⊆
        ⋃ z ∈ S, (symmDiff (En (φ n)) (En (φ m)) ∩ dyadicCube d j z) := by
      intro x ⟨hxAB, hxB⟩
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (ball_subset_coveringCubes j r hxB)
      exact Set.mem_iUnion₂.mpr ⟨z, hz, hxAB, hxz⟩
    calc volume (symmDiff (En (φ n)) (En (φ m)) ∩ Metric.ball (0 : E d) r)
        ≤ volume (⋃ z ∈ S, (symmDiff (En (φ n)) (En (φ m)) ∩ dyadicCube d j z)) := measure_mono hsub
      _ ≤ ∑ z ∈ S, volume (symmDiff (En (φ n)) (En (φ m)) ∩ dyadicCube d j z) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ z ∈ S,
            ((∫⁻ x in dyadicCube d j z, ENNReal.ofReal |ind (En (φ n)) x - avg (En (φ n)) j z|) +
             volume (dyadicCube d j 0) * ENNReal.ofReal |avg (En (φ n)) j z - avg (En (φ m)) j z| +
             (∫⁻ x in dyadicCube d j z, ENNReal.ofReal |ind (En (φ m)) x - avg (En (φ m)) j z|)) :=
          Finset.sum_le_sum fun z _ =>
            volume_symmDiff_inter_dyadicCube_le (hmeas (φ n)) (hmeas (φ m)) j z
      _ = (∑ z ∈ S, ∫⁻ x in dyadicCube d j z,
              ENNReal.ofReal |ind (En (φ n)) x - avg (En (φ n)) j z|) +
          (∑ z ∈ S, volume (dyadicCube d j 0) *
              ENNReal.ofReal |avg (En (φ n)) j z - avg (En (φ m)) j z|) +
          (∑ z ∈ S, ∫⁻ x in dyadicCube d j z,
              ENNReal.ofReal |ind (En (φ m)) x - avg (En (φ m)) j z|) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := by
          gcongr
          · exact happrox n (le_trans (le_max_left N₁ N₂) hn)
          · exact happrox m (le_trans (le_max_left N₁ N₂) hm)
      _ = ENNReal.ofReal (ε / 3 + ε / 3 + ε / 3) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal ε := by ring_nf
  have hM : ∀ k : ℕ, ∃ M : ℕ, ∀ n m, M ≤ n → M ≤ m →
      volume (symmDiff (En (φ n)) (En (φ m)) ∩ Metric.ball 0 (k : ℝ)) ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) :=
    fun k => hCauchy (k : ℝ) ((2 : ℝ)⁻¹ ^ k) (by positivity)
  choose M hM using hM
  let ψ : ℕ → ℕ := Nat.rec (M 0) (fun k prev => max (prev + 1) (M (k + 1)))
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (le_max_left _ _)
  have hM_le : ∀ k : ℕ, M k ≤ ψ k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hstep : ∀ k : ℕ,
      volume (symmDiff (En (φ (ψ k))) (En (φ (ψ (k + 1)))) ∩ Metric.ball 0 (k : ℝ)) ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := fun k =>
    hM k (ψ k) (ψ (k + 1)) (hM_le k)
      (le_trans (hM_le k) (le_of_lt (hψ_strict (Nat.lt_succ_self k))))
  let A : Set (E d) := ⋂ N : ℕ, ⋃ m : ℕ, En (φ (ψ (N + m)))
  refine ⟨φ ∘ ψ, A, hφ.comp hψ_strict, ?_, ?_⟩
  · exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun m => hmeas (φ (ψ (N + m)))
  · intro r
    let R : ℕ := ⌈r⌉₊
    have hbound : ∀ n ≥ R,
        volume (symmDiff (En (φ (ψ n))) A ∩ Metric.ball (0 : E d) r) ≤
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * 2) := by
      intro n hn
      have hsub : symmDiff (En (φ (ψ n))) A ∩ Metric.ball (0 : E d) r ⊆
          ⋃ m : ℕ, (symmDiff (En (φ (ψ (n + m)))) (En (φ (ψ (n + m + 1)))) ∩
            Metric.ball (0 : E d) r) := by
        intro x ⟨hx1, hx2⟩
        obtain ⟨m, hm⟩ :=
          Set.mem_iUnion.mp (symmDiff_limsup_subset (G := fun k => En (φ (ψ k))) n hx1)
        exact Set.mem_iUnion.mpr ⟨m, hm, hx2⟩
      have hgeo : ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) = ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
          (summable_geometric_of_lt_one (by positivity) (by norm_num))]
        rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        norm_num
      calc volume (symmDiff (En (φ (ψ n))) A ∩ Metric.ball (0 : E d) r)
          ≤ volume (⋃ m : ℕ, (symmDiff (En (φ (ψ (n + m)))) (En (φ (ψ (n + m + 1)))) ∩
              Metric.ball (0 : E d) r)) := measure_mono hsub
        _ ≤ ∑' m : ℕ, volume (symmDiff (En (φ (ψ (n + m)))) (En (φ (ψ (n + m + 1)))) ∩
              Metric.ball (0 : E d) r) := measure_iUnion_le _
        _ ≤ ∑' m : ℕ, volume (symmDiff (En (φ (ψ (n + m)))) (En (φ (ψ (n + m + 1)))) ∩
              Metric.ball (0 : E d) ((n + m : ℕ) : ℝ)) := by
              refine ENNReal.tsum_le_tsum fun m => measure_mono ?_
              refine Set.inter_subset_inter Subset.rfl (Metric.ball_subset_ball ?_)
              have h1 : r ≤ (R : ℝ) := Nat.le_ceil r
              have h2 : (R : ℝ) ≤ ((n + m : ℕ) : ℝ) := by
                exact_mod_cast le_trans hn (Nat.le_add_right n m)
              exact le_trans h1 h2
        _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + m)) :=
              ENNReal.tsum_le_tsum fun m => hstep (n + m)
        _ = ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := by
              refine tsum_congr fun m => ?_
              rw [pow_add, ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) * ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := by
              rw [ENNReal.tsum_mul_left]
        _ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * 2) := by
              rw [hgeo, ← ENNReal.ofReal_mul (by positivity)]
    have htop : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * 2)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h0 : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n * 2) atTop (𝓝 0) := by
        have hmul := hpow.mul_const (2 : ℝ)
        rw [zero_mul] at hmul
        exact hmul
      have h := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp h0
      rw [ENNReal.ofReal_zero] at h
      exact h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Eventually.of_forall fun _ => zero_le)
      (Filter.eventually_atTop.mpr ⟨R, hbound⟩)

end OptimalBalls

end
