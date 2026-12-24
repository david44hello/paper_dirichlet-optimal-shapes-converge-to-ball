-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Profiles
public import OptimalBalls.Extract

/-! # Lemma 5.1 of the paper: nearly optimal sets converge to the ball -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-! ### Auxiliary lemmas -/

private def ofCoords (f : Fin d → ℝ) : E d :=
  { ofLp := f }

private lemma ofCoords_apply (f : Fin d → ℝ) (i : Fin d) : ofCoords f i = f i := rfl

private lemma proj_eq (i : Fin d) (x : E d) : EuclideanSpace.proj i x = x i := rfl

private lemma dilate_eq_preimage (R : ℝ) (A : Set (E d)) :
    dilate R A = (fun x : E d => R⁻¹ • x) ⁻¹' A := rfl

private lemma translate_eq_preimage (A : Set (E d)) (y : E d) :
    translate A y = (fun x : E d => x - y) ⁻¹' A := rfl

private lemma isOpen_translate {A : Set (E d)} (hA : IsOpen A) (y : E d) : IsOpen (translate A y) :=
  hA.preimage (continuous_id.sub continuous_const)

private lemma measurableSet_translate {A : Set (E d)} (hA : MeasurableSet A) (y : E d) :
    MeasurableSet (translate A y) :=
  hA.preimage (measurable_id.sub measurable_const)

private lemma translate_translate (A : Set (E d)) (y z : E d) :
    translate (translate A y) z = translate A (y + z) := by
  ext x
  simp only [translate_eq_preimage, Set.mem_preimage, sub_sub, add_comm]

private lemma translate_symmDiff (A B : Set (E d)) (y : E d) :
    translate (symmDiff A B) y = symmDiff (translate A y) (translate B y) := by
  ext x
  simp only [translate_eq_preimage, Set.mem_preimage, symmDiff_def, Set.sup_eq_union,
    Set.mem_union, Set.mem_diff]

private lemma translate_inter_ball (A : Set (E d)) (y : E d) (r : ℝ) :
    translate (A ∩ Metric.ball y r) (-y) = translate A (-y) ∩ Metric.ball 0 r := by
  ext x
  simp only [translate_eq_preimage, Set.mem_preimage, Set.mem_inter_iff, sub_neg_eq_add,
    Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]

private lemma volume_real_translate (A : Set (E d)) (y : E d) :
    volume.real (translate A y) = volume.real A := by
  simp only [Measure.real, volume_translate]

private lemma volume_real_symmDiff_translate_shift (A : Set (E d)) (u z : E d) :
    volume.real (symmDiff (translate A u) (translate (translate A u) z)) =
      volume.real (symmDiff A (translate A z)) := by
  have h : translate (translate A u) z = translate (translate A z) u := by
    rw [translate_translate, add_comm, ← translate_translate]
  rw [h, ← translate_symmDiff, volume_real_translate]

private lemma volume_real_dilate {R : ℝ} (hR : 0 < R) (A : Set (E d)) :
    volume.real (dilate R A) = R ^ d * volume.real A := by
  simp only [Measure.real, volume_dilate hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le d)]

private lemma symmDiff_inter_right (A B C : Set (E d)) :
    symmDiff (A ∩ C) (B ∩ C) = symmDiff A B ∩ C := by
  ext x
  simp only [symmDiff_def, Set.sup_eq_union, Set.mem_union, Set.mem_diff, Set.mem_inter_iff]
  tauto

private lemma symmDiff_subset_union_symmDiff (A B C : Set (E d)) :
    symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
  intro x hx
  simp only [symmDiff_def, Set.sup_eq_union, Set.mem_union, Set.mem_diff] at hx ⊢
  by_cases hB : x ∈ B <;> tauto

private lemma symmDiff_subset_union (A B : Set (E d)) : symmDiff A B ⊆ A ∪ B := by
  intro x hx
  simp only [symmDiff_def, Set.sup_eq_union, Set.mem_union, Set.mem_diff] at hx ⊢
  tauto

private lemma volume_symmDiff_ne_top {S T : Set (E d)} (hS : volume S ≠ ⊤) (hT : volume T ≠ ⊤) :
    volume (symmDiff S T) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hS, hT⟩)
    ((measure_mono (symmDiff_subset_union S T)).trans (measure_union_le S T))

private lemma abs_volume_real_sub_le {S T : Set (E d)} (hS : volume S ≠ ⊤) (hT : volume T ≠ ⊤) :
    |volume.real S - volume.real T| ≤ volume.real (symmDiff S T) := by
  have hST : volume (symmDiff S T) ≠ ⊤ := volume_symmDiff_ne_top hS hT
  have h1 : volume.real S ≤ volume.real T + volume.real (symmDiff S T) := by
    have hsub : S ⊆ T ∪ symmDiff S T := by
      intro x hx
      simp only [symmDiff_def, Set.sup_eq_union, Set.mem_union, Set.mem_diff]
      by_cases h : x ∈ T <;> tauto
    have hm : volume S ≤ volume T + volume (symmDiff S T) :=
      (measure_mono hsub).trans (measure_union_le T (symmDiff S T))
    simpa only [Measure.real, ENNReal.toReal_add hT hST] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hT, hST⟩) hm
  have h2 : volume.real T ≤ volume.real S + volume.real (symmDiff S T) := by
    have hsub : T ⊆ S ∪ symmDiff S T := by
      intro x hx
      simp only [symmDiff_def, Set.sup_eq_union, Set.mem_union, Set.mem_diff]
      by_cases h : x ∈ S <;> tauto
    have hm : volume T ≤ volume S + volume (symmDiff S T) :=
      (measure_mono hsub).trans (measure_union_le S (symmDiff S T))
    simpa only [Measure.real, ENNReal.toReal_add hS hST] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS, hST⟩) hm
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma volume_real_mono {S T : Set (E d)} (h : S ⊆ T) (hT : volume T ≠ ⊤) :
    volume.real S ≤ volume.real T :=
  ENNReal.toReal_mono hT (measure_mono h)

private lemma volume_real_union_le {S T : Set (E d)} (hS : volume S ≠ ⊤) (hT : volume T ≠ ⊤) :
    volume.real (S ∪ T) ≤ volume.real S + volume.real T := by
  simpa only [Measure.real, ENNReal.toReal_add hS hT] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS, hT⟩) (measure_union_le S T)

private lemma volume_real_biUnion_finset_le {ι : Type*} (s : Finset ι) (f : ι → Set (E d))
    (hf : ∀ i ∈ s, volume (f i) ≠ ⊤) :
    volume.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, volume.real (f i) := by
  simpa only [Measure.real, ENNReal.toReal_sum hf] using
    ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hf) (measure_biUnion_finset_le s f)

private lemma closedBall_eq_dilate {r : ℝ} (hr : 0 < r) :
    Metric.closedBall (0 : E d) r = dilate r (Metric.closedBall 0 1) := by
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right, dilate_eq_preimage, Set.mem_preimage,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
  rw [inv_mul_le_iff₀ hr, mul_one]

private lemma volume_real_closedBall_one_pos : 0 < volume.real (Metric.closedBall (0 : E d) 1) := by
  have hpos : 0 < volume (Metric.closedBall (0 : E d) 1) :=
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  exact ENNReal.toReal_pos hpos.ne' measure_closedBall_lt_top.ne

/-! ### Grid cubes and `low_density_mass` -/

private def gridCube (ℓ : ℝ) (z : Fin d → ℤ) : Set (E d) :=
  {x : E d | ∀ i, ℓ * z i ≤ x i ∧ x i < ℓ * (z i + 1)}

private lemma measurableSet_gridCube (ℓ : ℝ) (z : Fin d → ℤ) : MeasurableSet (gridCube ℓ z) := by
  have heq : gridCube ℓ z =
      ⋂ i : Fin d, {x : E d | ℓ * z i ≤ EuclideanSpace.proj i x} ∩
        {x : E d | EuclideanSpace.proj i x < ℓ * (z i + 1)} := by
    ext x
    simp [gridCube, proj_eq]
  rw [heq]
  refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
  · exact measurableSet_le measurable_const (EuclideanSpace.proj i).continuous.measurable
  · exact measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const

private lemma gridCube_pairwise_disjoint {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Pairwise (fun z₁ z₂ => Disjoint (gridCube (d := d) ℓ z₁) (gridCube (d := d) ℓ z₂)) := by
  intro z₁ z₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ => hne (funext fun i => ?_)
  have h1 : (z₁ i : ℝ) < (z₂ i : ℝ) + 1 :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt (hx₁ i).1 (hx₂ i).2) hℓ.le
  have h2 : (z₂ i : ℝ) < (z₁ i : ℝ) + 1 :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt (hx₂ i).1 (hx₁ i).2) hℓ.le
  have hi1 : z₁ i < z₂ i + 1 := by exact_mod_cast h1
  have hi2 : z₂ i < z₁ i + 1 := by exact_mod_cast h2
  omega

private lemma mem_gridCube_floor {ℓ : ℝ} (hℓ : 0 < ℓ) (x : E d) :
    x ∈ gridCube ℓ (fun i => ⌊x i / ℓ⌋) := by
  intro i
  constructor
  · have h1 : (⌊x i / ℓ⌋ : ℝ) ≤ x i / ℓ := Int.floor_le (x i / ℓ)
    calc ℓ * (⌊x i / ℓ⌋ : ℝ) ≤ ℓ * (x i / ℓ) := mul_le_mul_of_nonneg_left h1 hℓ.le
      _ = x i := mul_div_cancel₀ _ hℓ.ne'
  · have h2 : x i / ℓ < (⌊x i / ℓ⌋ : ℝ) + 1 := Int.lt_floor_add_one (x i / ℓ)
    calc x i = ℓ * (x i / ℓ) := (mul_div_cancel₀ _ hℓ.ne').symm
      _ < ℓ * ((⌊x i / ℓ⌋ : ℝ) + 1) := mul_lt_mul_of_pos_left h2 hℓ

private lemma gridCube_eq_translate_dilate {ℓ : ℝ} (hℓ : 0 < ℓ) (z : Fin d → ℤ) :
    gridCube ℓ z = translate (dilate ℓ (gridCube 1 0)) (ofCoords fun i => ℓ * z i) := by
  ext x
  simp only [gridCube, translate_eq_preimage, dilate_eq_preimage, Set.mem_preimage]
  constructor <;> intro hx i
  · have hcoord : (ℓ⁻¹ • (x - ofCoords fun j => ℓ * z j)) i = ℓ⁻¹ * (x i - ℓ * z i) := by
      change EuclideanSpace.proj i (ℓ⁻¹ • (x - ofCoords fun j => ℓ * z j)) = _
      rw [map_smul, map_sub, proj_eq, proj_eq, ofCoords_apply, smul_eq_mul]
    rw [hcoord]
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_add, mul_one]
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hℓ.le) (sub_nonneg.mpr (hx i).1)
    · rw [inv_mul_lt_iff₀ hℓ, mul_one]
      linarith [(hx i).2]
  · have hcoord : (ℓ⁻¹ • (x - ofCoords fun j => ℓ * z j)) i = ℓ⁻¹ * (x i - ℓ * z i) := by
      change EuclideanSpace.proj i (ℓ⁻¹ • (x - ofCoords fun j => ℓ * z j)) = _
      rw [map_smul, map_sub, proj_eq, proj_eq, ofCoords_apply, smul_eq_mul]
    have hxi := hx i
    rw [hcoord] at hxi
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_add, mul_one] at hxi
    constructor
    · have := (mul_nonneg_iff_of_pos_left (inv_pos.mpr hℓ)).mp hxi.1
      linarith
    · have := (inv_mul_lt_iff₀ hℓ).mp hxi.2
      linarith

private lemma one_le_volume_gridCube_zero : (1 : ℝ≥0∞) ≤ volume (gridCube (d := d) 1 0) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hpar : volume (parallelepiped b) = 1 := b.volume_parallelepiped
  have hsub : parallelepiped b ⊆ gridCube 1 0 ∪ ⋃ i : Fin d, {x : E d | x i = 1} := by
    intro x hx
    unfold parallelepiped at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hcoord : ∀ i : Fin d, (∑ j : Fin d, t j • b j) i = t i := by
      intro i
      have hrepr : ∀ j : Fin d, b.repr (ofCoords t) j = t j := by
        intro j
        first | rfl | simp [b, ofCoords_apply]
      have hsum : ∑ j : Fin d, t j • b j = ofCoords t := by
        simpa only [hrepr] using b.sum_repr (ofCoords t)
      rw [hsum, ofCoords_apply]
    by_cases h1 : ∃ i : Fin d, t i = 1
    · rcases h1 with ⟨i, hi⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, by simp [hcoord i, hi]⟩)
    · push Not at h1
      left
      intro i
      rw [hcoord i]
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_add, mul_one]
      exact ⟨ht0 i, lt_of_le_of_ne (ht1 i) (h1 i)⟩
  have hzero : ∀ i : Fin d, volume ({x : E d | x i = 1}) = 0 := by
    intro i
    let H : Submodule ℝ (E d) := LinearMap.ker (EuclideanSpace.proj i : E d →L[ℝ] ℝ).toLinearMap
    let e_i : E d := ofCoords (fun j => if j = i then 1 else 0)
    have hEq : {x : E d | x i = 1} = translate (H : Set (E d)) e_i := by
      ext x
      change x i = 1 ↔ EuclideanSpace.proj i (x - e_i) = 0
      rw [map_sub, proj_eq, proj_eq, ofCoords_apply]
      simp [sub_eq_zero]
    have hne : H ≠ ⊤ := by
      intro htop
      have hmem : e_i ∈ H := by rw [htop]; trivial
      have h0 : EuclideanSpace.proj i e_i = 0 := hmem
      rw [proj_eq, ofCoords_apply] at h0
      simp at h0
    rw [hEq, volume_translate]
    exact Measure.addHaar_submodule volume H hne
  have hle : volume (parallelepiped b) ≤
      volume (gridCube (d := d) 1 0) + ∑' i : Fin d, volume ({x : E d | x i = 1}) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _)))
  simpa [hpar, hzero] using hle

private lemma ofReal_pow_le_volume_gridCube {ℓ : ℝ} (hℓ : 0 < ℓ) (z : Fin d → ℤ) :
    ENNReal.ofReal (ℓ ^ d) ≤ volume (gridCube ℓ z) := by
  rw [gridCube_eq_translate_dilate hℓ, volume_translate, volume_dilate hℓ]
  calc ENNReal.ofReal (ℓ ^ d)
      = ENNReal.ofReal (ℓ ^ d) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (ℓ ^ d) * volume (gridCube 1 0) := by
        gcongr
        exact one_le_volume_gridCube_zero

private lemma gridCube_norm_sub_le {ℓ : ℝ} (hℓ : 0 < ℓ) {z : Fin d → ℤ} {x y : E d}
    (hx : x ∈ gridCube ℓ z) (hy : y ∈ gridCube ℓ z) :
    ‖x - y‖ ≤ Real.sqrt d * ℓ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ i : Fin d, ‖(x - y) i‖ ^ 2
      ≤ ∑ _i : Fin d, ℓ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hcoord : (x - y) i = x i - y i := by
          change EuclideanSpace.proj i (x - y) = _
          rw [map_sub, proj_eq, proj_eq]
        rw [hcoord, Real.norm_eq_abs, sq_abs]
        have habs : |x i - y i| ≤ ℓ := abs_le.mpr ⟨by linarith [(hx i).1, (hy i).2],
          by linarith [(hx i).2, (hy i).1]⟩
        nlinarith [sq_abs (x i - y i), abs_nonneg (x i - y i)]
    _ = (d : ℝ) * ℓ ^ 2 := by simp
    _ = (Real.sqrt d * ℓ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

private lemma gridCube_norm_sub_corner_le {ℓ : ℝ} (hℓ : 0 < ℓ) {z : Fin d → ℤ} {x : E d}
    (hx : x ∈ gridCube ℓ z) :
    ‖x - ofCoords (fun i => ℓ * z i)‖ ≤ Real.sqrt d * ℓ := by
  have hc : ofCoords (fun i => ℓ * z i) ∈ gridCube ℓ z := by
    intro i
    rw [ofCoords_apply]
    exact ⟨le_rfl, by linarith⟩
  exact gridCube_norm_sub_le hℓ hx hc

/-- Cubes of side `ℓ` in which the set has density at most one half carry little volume. -/
theorem low_density_mass (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (A : Set (E d)), MeasurableSet A → volume A ≠ ⊤ →
    ∀ (C' ℓ : ℝ), 0 < ℓ → (∀ z : E d, ‖z‖ ≤ Real.sqrt d * ℓ → volume.real (symmDiff A (translate A z)) ≤ C') →
    ∃ Z : Finset (Fin d → ℤ), (Z.card : ℝ) * ℓ ^ d ≤ 2 * volume.real A ∧
      volume.real (A \ ⋃ z ∈ Z, {x : E d | ∀ i, ℓ * z i ≤ x i ∧ x i < ℓ * (z i + 1)}) ≤ C * C' := by
  refine ⟨2 * (Real.sqrt d) ^ d * volume.real (Metric.closedBall (0 : E d) 1), ?_, ?_⟩
  · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hvolpos := volume_real_closedBall_one_pos (d := d)
    positivity
  · intro A hA hAvol C' ℓ hℓ hmod
    have hC'_nonneg : 0 ≤ C' := by
      have h0 : ‖(0 : E d)‖ ≤ Real.sqrt d * ℓ := by simp; positivity
      exact ENNReal.toReal_nonneg.trans (hmod 0 h0)
    have hℓd_pos : 0 < ℓ ^ d := pow_pos hℓ d
    let W := gridCube (d := d) ℓ
    have hW_meas : ∀ z, MeasurableSet (W z) := measurableSet_gridCube ℓ
    have hW_disj : Pairwise (fun z₁ z₂ => Disjoint (W z₁) (W z₂)) := gridCube_pairwise_disjoint hℓ
    let S : Set (Fin d → ℤ) := {z | ℓ ^ d / 2 < volume.real (A ∩ W z)}
    have hfin_bound : ∀ F : Finset (Fin d → ℤ), (F : Set (Fin d → ℤ)) ⊆ S →
        (F.card : ℝ) * ℓ ^ d ≤ 2 * volume.real A := by
      intro F hFS
      have hdisjF : Set.PairwiseDisjoint (F : Set (Fin d → ℤ)) (fun z => A ∩ W z) := by
        intro z₁ _ z₂ _ hne
        exact (hW_disj hne).mono Set.inter_subset_right Set.inter_subset_right
      have hsum : ∑ z ∈ F, volume (A ∩ W z) ≤ volume A := by
        rw [← measure_biUnion_finset hdisjF (fun z _ => hA.inter (hW_meas z))]
        exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
      have hsum_real : ∑ z ∈ F, volume.real (A ∩ W z) ≤ volume.real A := by
        have hne : ∀ z ∈ F, volume (A ∩ W z) ≠ ⊤ := fun z _ =>
          ne_top_of_le_ne_top hAvol (measure_mono Set.inter_subset_left)
        simpa only [Measure.real, ENNReal.toReal_sum hne] using ENNReal.toReal_mono hAvol hsum
      have hlow : (F.card : ℝ) * (ℓ ^ d / 2) ≤ ∑ z ∈ F, volume.real (A ∩ W z) := by
        calc (F.card : ℝ) * (ℓ ^ d / 2)
            = ∑ _z ∈ F, (ℓ ^ d / 2) := by simp
          _ ≤ ∑ z ∈ F, volume.real (A ∩ W z) :=
              Finset.sum_le_sum fun z hz => (hFS hz).le
      linarith
    have hS_fin : S.Finite := by
      by_contra hinf
      rw [Set.not_finite] at hinf
      obtain ⟨F, hFS, hFcard⟩ := hinf.exists_subset_card_eq (⌊2 * volume.real A / ℓ ^ d⌋₊ + 1)
      have hb := hfin_bound F hFS
      have hlt : 2 * volume.real A / ℓ ^ d < (F.card : ℝ) := by
        rw [hFcard]
        push_cast
        exact Nat.lt_floor_add_one _
      have := (div_lt_iff₀ hℓd_pos).mp hlt
      linarith
    let Z : Finset (Fin d → ℤ) := hS_fin.toFinset
    have hZ_card : (Z.card : ℝ) * ℓ ^ d ≤ 2 * volume.real A :=
      hfin_bound Z (by intro z hz; exact hS_fin.mem_toFinset.mp hz)
    refine ⟨Z, hZ_card, ?_⟩
    -- Express the uncovered part as a disjoint countable union over z ∉ Z
    let rem : Set (E d) := A \ ⋃ z ∈ Z, W z
    have hrem_eq : rem = ⋃ z : Fin d → ℤ, if z ∈ Z then ∅ else A ∩ W z := by
      ext x
      constructor
      · rintro ⟨hxA, hxU⟩
        refine Set.mem_iUnion.mpr ⟨fun i => ⌊x i / ℓ⌋, ?_⟩
        have hxW : x ∈ W (fun i => ⌊x i / ℓ⌋) := mem_gridCube_floor hℓ x
        have hnotZ : (fun i => ⌊x i / ℓ⌋) ∉ Z := fun hmem =>
          hxU (Set.mem_biUnion hmem hxW)
        simp [hnotZ, hxA, hxW]
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨z, hxz⟩
        by_cases hz : z ∈ Z
        · simp [hz] at hxz
        · simp only [hz, ↓reduceIte] at hxz
          refine ⟨hxz.1, ?_⟩
          intro hxU
          rcases Set.mem_iUnion₂.mp hxU with ⟨z', hz', hxz'⟩
          have hne : z ≠ z' := fun h => hz (h ▸ hz')
          exact Set.disjoint_left.mp (hW_disj hne) hxz.2 hxz'
    have hrem_vol : volume rem = ∑' z : Fin d → ℤ, if z ∈ Z then 0 else volume (A ∩ W z) := by
      rw [hrem_eq, measure_iUnion]
      · congr 1; ext z
        by_cases hz : z ∈ Z <;> simp [hz]
      · intro z₁ z₂ hne
        change Disjoint (if z₁ ∈ Z then ∅ else A ∩ W z₁) (if z₂ ∈ Z then ∅ else A ∩ W z₂)
        by_cases h1 : z₁ ∈ Z
        · simp [h1]
        · by_cases h2 : z₂ ∈ Z
          · simp [h2]
          · simp only [h1, h2, ↓reduceIte]
            exact (hW_disj hne).mono Set.inter_subset_right Set.inter_subset_right
      · intro z
        by_cases hz : z ∈ Z
        · simp [hz]
        · simp only [hz, ↓reduceIte]
          exact hA.inter (hW_meas z)
    -- For every z ∉ Z, volume (W z \ A) ≥ ℓ^d / 2
    have hlow_compl : ∀ z : Fin d → ℤ, z ∉ Z →
        ENNReal.ofReal (ℓ ^ d / 2) ≤ volume (W z \ A) := by
      intro z hz
      have hle_real : volume.real (A ∩ W z) ≤ ℓ ^ d / 2 := by
        have hnotS : z ∉ S := fun h => hz (hS_fin.mem_toFinset.mpr h)
        exact not_lt.mp hnotS
      have hne_top : volume (A ∩ W z) ≠ ⊤ :=
        ne_top_of_le_ne_top hAvol (measure_mono Set.inter_subset_left)
      have hle_enn : volume (A ∩ W z) ≤ ENNReal.ofReal (ℓ ^ d / 2) := by
        rw [← ENNReal.ofReal_toReal hne_top]
        exact ENNReal.ofReal_le_ofReal hle_real
      have hsplit : volume (A ∩ W z) + volume (W z \ A) = volume (W z) := by
        have hdisj : Disjoint (A ∩ W z) (W z \ A) :=
          Set.disjoint_left.mpr fun x hx₁ hx₂ => hx₂.2 hx₁.1
        have hunion : (A ∩ W z) ∪ (W z \ A) = W z := by
          ext x
          by_cases hx : x ∈ A <;> simp [hx]
        rw [← measure_union hdisj ((hW_meas z).diff hA), hunion]
      have hadd : ENNReal.ofReal (ℓ ^ d / 2) + ENNReal.ofReal (ℓ ^ d / 2) ≤
          ENNReal.ofReal (ℓ ^ d / 2) + volume (W z \ A) := by
        calc ENNReal.ofReal (ℓ ^ d / 2) + ENNReal.ofReal (ℓ ^ d / 2)
            = ENNReal.ofReal (ℓ ^ d / 2 + ℓ ^ d / 2) :=
              (ENNReal.ofReal_add (by positivity) (by positivity)).symm
          _ = ENNReal.ofReal (ℓ ^ d) := by congr 1; ring
          _ ≤ volume (W z) := ofReal_pow_le_volume_gridCube hℓ z
          _ = volume (A ∩ W z) + volume (W z \ A) := hsplit.symm
          _ ≤ ENNReal.ofReal (ℓ ^ d / 2) + volume (W z \ A) := add_le_add hle_enn le_rfl
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hadd
    -- Double lintegral bound
    let B : Set (E d) := Metric.closedBall 0 (Real.sqrt d * ℓ)
    have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hmain_enn : ENNReal.ofReal (ℓ ^ d / 2) * volume rem ≤
        ENNReal.ofReal C' * volume B := by
      calc ENNReal.ofReal (ℓ ^ d / 2) * volume rem
          = ENNReal.ofReal (ℓ ^ d / 2) *
              ∑' z : Fin d → ℤ, if z ∈ Z then 0 else volume (A ∩ W z) := by rw [hrem_vol]
        _ = ∑' z : Fin d → ℤ,
              ENNReal.ofReal (ℓ ^ d / 2) * (if z ∈ Z then 0 else volume (A ∩ W z)) :=
            ENNReal.tsum_mul_left.symm
        _ ≤ ∑' z : Fin d → ℤ, volume (A ∩ W z) * volume (W z \ A) := by
            refine ENNReal.tsum_le_tsum fun z => ?_
            by_cases hz : z ∈ Z
            · simp [hz]
            · simp only [hz, ↓reduceIte]
              rw [mul_comm (volume (A ∩ W z))]
              gcongr
              exact hlow_compl z hz
        _ = ∑' z : Fin d → ℤ,
              ∫⁻ x, ∫⁻ y, (W z ∩ A).indicator 1 x * (W z \ A).indicator 1 y := by
            congr 1; ext z
            have hm_diff : Measurable ((W z \ A).indicator (1 : E d → ℝ≥0∞)) :=
              measurable_const.indicator ((hW_meas z).diff hA)
            have hm_inter : Measurable ((W z ∩ A).indicator (1 : E d → ℝ≥0∞)) :=
              measurable_const.indicator ((hW_meas z).inter hA)
            have hinner : ∀ x : E d,
                ∫⁻ y, (W z ∩ A).indicator (1 : E d → ℝ≥0∞) x * (W z \ A).indicator 1 y =
                  (W z ∩ A).indicator 1 x * volume (W z \ A) := by
              intro x
              rw [lintegral_const_mul _ hm_diff, lintegral_indicator_one ((hW_meas z).diff hA)]
            simp_rw [hinner]
            rw [lintegral_mul_const _ hm_inter, lintegral_indicator_one ((hW_meas z).inter hA),
              Set.inter_comm]
        _ = ∫⁻ x, ∫⁻ y,
              ∑' z : Fin d → ℤ, (W z ∩ A).indicator 1 x * (W z \ A).indicator 1 y := by
            have hswap1 : ∀ x : E d,
                ∫⁻ y, ∑' z : Fin d → ℤ, (W z ∩ A).indicator (1 : E d → ℝ≥0∞) x * (W z \ A).indicator 1 y =
                  ∑' z : Fin d → ℤ, ∫⁻ y, (W z ∩ A).indicator 1 x * (W z \ A).indicator 1 y := by
              intro x
              refine lintegral_tsum fun z => ?_
              exact (measurable_const.mul
                (measurable_const.indicator ((hW_meas z).diff hA))).aemeasurable
            simp_rw [hswap1]
            symm
            refine lintegral_tsum fun z => ?_
            have hm_diff : Measurable ((W z \ A).indicator (1 : E d → ℝ≥0∞)) :=
              measurable_const.indicator ((hW_meas z).diff hA)
            have hinner : (fun x => ∫⁻ y, (W z ∩ A).indicator (1 : E d → ℝ≥0∞) x * (W z \ A).indicator 1 y) =
                fun x => (W z ∩ A).indicator 1 x * volume (W z \ A) := by
              ext x
              rw [lintegral_const_mul _ hm_diff, lintegral_indicator_one ((hW_meas z).diff hA)]
            rw [hinner]
            exact ((measurable_const.indicator ((hW_meas z).inter hA)).mul measurable_const).aemeasurable
        _ ≤ ∫⁻ x, ∫⁻ y, B.indicator 1 (x - y) * A.indicator 1 x * Aᶜ.indicator 1 y := by
            refine lintegral_mono fun x => lintegral_mono fun y => ?_
            let z₀ : Fin d → ℤ := fun i => ⌊x i / ℓ⌋
            have hsingle : (∑' z : Fin d → ℤ,
                (W z ∩ A).indicator (1 : E d → ℝ≥0∞) x * (W z \ A).indicator 1 y) =
                (W z₀ ∩ A).indicator 1 x * (W z₀ \ A).indicator 1 y := by
              refine tsum_eq_single z₀ fun z hne => ?_
              have hxnot : x ∉ W z :=
                Set.disjoint_left.mp (hW_disj hne.symm) (mem_gridCube_floor hℓ x)
              have hxnot' : x ∉ W z ∩ A := fun h => hxnot h.1
              simp [hxnot']
            rw [hsingle]
            by_cases h1 : x ∈ W z₀ ∩ A
            · by_cases h2 : y ∈ W z₀ \ A
              · have hBmem : x - y ∈ B := by
                  simp only [B, Metric.mem_closedBall, dist_zero_right]
                  exact gridCube_norm_sub_le hℓ h1.1 h2.1
                simp [h1, h2, h1.2, h2.2, hBmem]
              · simp [h2]
            · simp [h1]
        _ = ∫⁻ x, ∫⁻ t, B.indicator 1 t * A.indicator 1 x * Aᶜ.indicator 1 (x - t) := by
            refine lintegral_congr fun x => ?_
            have hsub := lintegral_sub_left_eq_self (μ := volume)
              (f := fun y => B.indicator (1 : E d → ℝ≥0∞) (x - y) * A.indicator 1 x * Aᶜ.indicator 1 y) x
            rw [← hsub]
            refine lintegral_congr fun t => ?_
            rw [sub_sub_cancel]
        _ = ∫⁻ t, ∫⁻ x, B.indicator 1 t * A.indicator 1 x * Aᶜ.indicator 1 (x - t) := by
            refine lintegral_lintegral_swap ?_
            have hm1 : Measurable fun p : E d × E d => B.indicator (1 : E d → ℝ≥0∞) p.2 :=
              (measurable_const.indicator hB_meas).comp measurable_snd
            have hm2 : Measurable fun p : E d × E d => A.indicator (1 : E d → ℝ≥0∞) p.1 :=
              (measurable_const.indicator hA).comp measurable_fst
            have hm3 : Measurable fun p : E d × E d => Aᶜ.indicator (1 : E d → ℝ≥0∞) (p.1 - p.2) :=
              (measurable_const.indicator hA.compl).comp (measurable_fst.sub measurable_snd)
            exact ((hm1.mul hm2).mul hm3).aemeasurable
        _ ≤ ∫⁻ t, B.indicator (fun _ => ENNReal.ofReal C') t := by
            refine lintegral_mono fun t => ?_
            have hrew : (fun x => B.indicator (1 : E d → ℝ≥0∞) t * A.indicator 1 x * Aᶜ.indicator 1 (x - t)) =
                fun x => B.indicator 1 t * (A \ translate A t).indicator 1 x := by
              ext x
              rw [mul_assoc]
              congr 1
              by_cases hx : x ∈ A <;> by_cases hxt : x - t ∈ A <;>
                simp [translate_eq_preimage, hx, hxt]
            have hm_at : Measurable ((A \ translate A t).indicator (1 : E d → ℝ≥0∞)) :=
              measurable_const.indicator (hA.diff (measurableSet_translate hA t))
            rw [hrew, lintegral_const_mul _ hm_at,
              lintegral_indicator_one (hA.diff (measurableSet_translate hA t))]
            by_cases ht : t ∈ B
            · simp only [Set.indicator_of_mem ht, Pi.one_apply, one_mul]
              have hdiff_sub : A \ translate A t ⊆ symmDiff A (translate A t) :=
                fun x hx => Set.mem_symmDiff.mpr (Or.inl hx)
              have hne : volume (symmDiff A (translate A t)) ≠ ⊤ :=
                volume_symmDiff_ne_top hAvol (by rw [volume_translate]; exact hAvol)
              have htnorm : ‖t‖ ≤ Real.sqrt d * ℓ := by
                simpa [B, Metric.mem_closedBall, dist_zero_right] using ht
              calc volume (A \ translate A t)
                  ≤ volume (symmDiff A (translate A t)) := measure_mono hdiff_sub
                _ = ENNReal.ofReal (volume.real (symmDiff A (translate A t))) :=
                    (ENNReal.ofReal_toReal hne).symm
                _ ≤ ENNReal.ofReal C' := ENNReal.ofReal_le_ofReal (hmod t htnorm)
            · simp [ht]
        _ = ENNReal.ofReal C' * volume B := lintegral_indicator_const hB_meas (ENNReal.ofReal C')
    -- Convert the inequality to ℝ and cancel ℓ^d / 2
    have hB_vol : volume B =
        ENNReal.ofReal ((Real.sqrt d * ℓ) ^ d) * volume (Metric.closedBall (0 : E d) 1) := by
      have hrpos : 0 < Real.sqrt d * ℓ := by
        have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
        positivity
      rw [show B = dilate (Real.sqrt d * ℓ) (Metric.closedBall 0 1) from closedBall_eq_dilate hrpos,
        volume_dilate hrpos]
    have hB_ne_top : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
    have hmain_real : (ℓ ^ d / 2) * volume.real rem ≤
        C' * ((Real.sqrt d * ℓ) ^ d * volume.real (Metric.closedBall (0 : E d) 1)) := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_ne_top) hmain_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hC'_nonneg, hB_vol,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have hfinal : (ℓ ^ d / 2) * volume.real rem ≤
        (ℓ ^ d / 2) * (2 * (Real.sqrt d) ^ d * volume.real (Metric.closedBall (0 : E d) 1) * C') := by
      calc (ℓ ^ d / 2) * volume.real rem
          ≤ C' * ((Real.sqrt d * ℓ) ^ d * volume.real (Metric.closedBall (0 : E d) 1)) := hmain_real
        _ = (ℓ ^ d / 2) * (2 * (Real.sqrt d) ^ d * volume.real (Metric.closedBall (0 : E d) 1) * C') := by
            rw [mul_pow]; ring
    exact le_of_mul_le_mul_left hfinal (by positivity)

/-! ### Translation modulus -/

/-- The modulus of continuity for translations of sets with bounded surface-scaled excess. -/
theorem translation_modulus {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) : ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (A : Set (E d)) (M : ℝ),
    0 < R → IsOpen A → A.Nonempty → volume A ≠ ⊤ → excess γ (dilate R A) ≤ M * R ^ (d - 1) →
    ∀ z : E d, volume.real (symmDiff A (translate A z)) ≤ C * M * (‖z‖ + 1 / R) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c, hc, hce⟩ := excess_ge_vExc (d := d) hd1 hγ
  obtain ⟨C', hC', hsymm⟩ := symmDiff_translate_le (d := d) hd1
  refine ⟨C' / c, div_pos hC' hc, ?_⟩
  intro R A M hR hopen hne hvol hM z
  let Ω := dilate R A
  have hΩ_open : IsOpen Ω := isOpen_dilate hR hopen
  have hΩ_ne : Ω.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨R • x, ?_⟩
    change R⁻¹ • (R • x) ∈ A
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    exact hx
  have hΩ_vol : volume Ω ≠ ⊤ := by
    rw [volume_dilate hR]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol
  have hvExc : vExc Ω ≤ M * R ^ (d - 1) / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (hce Ω hΩ_open hΩ_ne hΩ_vol).trans hM
  have htrans_dil : translate Ω (R • z) = dilate R (translate A z) := by
    ext x
    change R⁻¹ • (x - R • z) ∈ A ↔ R⁻¹ • x - z ∈ A
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hsymm_dil : symmDiff Ω (translate Ω (R • z)) = dilate R (symmDiff A (translate A z)) := by
    rw [htrans_dil]
    ext x
    simp only [Ω, dilate_eq_preimage, Set.mem_preimage, symmDiff_def, Set.sup_eq_union,
      Set.mem_union, Set.mem_diff]
  have h1 : R ^ d * volume.real (symmDiff A (translate A z)) ≤
      C' * (1 + R * ‖z‖) * (M * R ^ (d - 1) / c) := by
    have hstep := hsymm Ω hΩ_open.measurableSet hΩ_vol (R • z)
    rw [hsymm_dil, volume_real_dilate hR, norm_smul, Real.norm_of_nonneg hR.le] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left hvExc (by positivity))
  have hRd : R ^ d = R ^ (d - 1) * R := by
    rw [← pow_succ, Nat.sub_add_cancel hd1]
  have h2 : C' * (1 + R * ‖z‖) * (M * R ^ (d - 1) / c) =
      R ^ d * ((C' / c) * M * (‖z‖ + 1 / R)) := by
    rw [hRd]
    field_simp [hR.ne', hc.ne']
    all_goals ring
  rw [h2] at h1
  exact le_of_mul_le_mul_left h1 (pow_pos hR d)

/-! ### `TendstoL1loc` and clustering helpers -/

private lemma TendstoL1loc.comp {Ω : ℕ → Set (E d)} {A : Set (E d)} (h : TendstoL1loc Ω A)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : TendstoL1loc (fun n => Ω (φ n)) A :=
  fun r => (h r).comp hφ

private lemma TendstoL1loc.tendsto_volume_real_inter_ball {Ω : ℕ → Set (E d)} {A : Set (E d)}
    (h : TendstoL1loc Ω A) (r : ℝ) :
    Tendsto (fun n => volume.real (Ω n ∩ Metric.ball 0 r)) atTop
      (𝓝 (volume.real (A ∩ Metric.ball 0 r))) := by
  have h0 : Tendsto (fun n => volume.real (symmDiff (Ω n) A ∩ Metric.ball 0 r)) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h r)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0)
  rw [Real.norm_eq_abs, ← symmDiff_inter_right]
  refine abs_volume_real_sub_le ?_ ?_
  · exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
  · exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)

private lemma TendstoL1loc.volume_le {Ω : ℕ → Set (E d)} {A : Set (E d)}
    (h : TendstoL1loc Ω A) {C : ℝ≥0∞} (hC : ∀ n, volume (Ω n) ≤ C) : volume A ≤ C := by
  have hball : ∀ k : ℕ, volume (A ∩ Metric.ball 0 (k : ℝ)) ≤ C := by
    intro k
    have hle : ∀ n, volume (A ∩ Metric.ball 0 (k : ℝ)) ≤
        C + volume (symmDiff (Ω n) A ∩ Metric.ball 0 (k : ℝ)) := by
      intro n
      have hsub : A ∩ Metric.ball 0 (k : ℝ) ⊆
          (Ω n ∩ Metric.ball 0 (k : ℝ)) ∪ (symmDiff (Ω n) A ∩ Metric.ball 0 (k : ℝ)) := by
        intro x ⟨hxA, hxb⟩
        by_cases hxΩ : x ∈ Ω n
        · exact Or.inl ⟨hxΩ, hxb⟩
        · exact Or.inr ⟨Set.mem_symmDiff.mpr (Or.inr ⟨hxA, hxΩ⟩), hxb⟩
      calc volume (A ∩ Metric.ball 0 (k : ℝ))
          ≤ volume (Ω n ∩ Metric.ball 0 (k : ℝ)) +
              volume (symmDiff (Ω n) A ∩ Metric.ball 0 (k : ℝ)) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ C + volume (symmDiff (Ω n) A ∩ Metric.ball 0 (k : ℝ)) :=
            add_le_add ((measure_mono Set.inter_subset_left).trans (hC n)) le_rfl
    have htend : Tendsto (fun n => C + volume (symmDiff (Ω n) A ∩ Metric.ball 0 (k : ℝ)))
        atTop (𝓝 (C + 0)) := tendsto_const_nhds.add (h (k : ℝ))
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall hle)
  have hmono : Monotone (fun k : ℕ => A ∩ Metric.ball 0 (k : ℝ)) := fun k₁ k₂ hk =>
    Set.inter_subset_inter_right A (Metric.ball_subset_ball (Nat.cast_le.mpr hk))
  have hunion : (⋃ k : ℕ, A ∩ Metric.ball 0 (k : ℝ)) = A := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨⌊‖x‖⌋₊ + 1, hx, by exact_mod_cast Nat.lt_floor_add_one ‖x‖⟩⟩
  have htend : Tendsto (fun k : ℕ => volume (A ∩ Metric.ball 0 (k : ℝ))) atTop (𝓝 (volume A)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := (volume : Measure (E d))) hmono
    rw [hunion] at ht
    exact ht
  exact le_of_tendsto htend (Eventually.of_forall hball)

private lemma tendsto_volume_real_inter_ball_nat {A : Set (E d)} (hA : volume A ≠ ⊤) :
    Tendsto (fun k : ℕ => volume.real (A ∩ Metric.ball 0 (k : ℝ))) atTop (𝓝 (volume.real A)) := by
  have hmono : Monotone (fun k : ℕ => A ∩ Metric.ball 0 (k : ℝ)) := fun k₁ k₂ hk =>
    Set.inter_subset_inter_right A (Metric.ball_subset_ball (Nat.cast_le.mpr hk))
  have hunion : (⋃ k : ℕ, A ∩ Metric.ball 0 (k : ℝ)) = A := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨⌊‖x‖⌋₊ + 1, hx, by exact_mod_cast Nat.lt_floor_add_one ‖x‖⟩⟩
  have htend : Tendsto (fun k : ℕ => volume (A ∩ Metric.ball 0 (k : ℝ))) atTop (𝓝 (volume A)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := (volume : Measure (E d))) hmono
    rw [hunion] at ht
    exact ht
  exact (ENNReal.tendsto_toReal hA).comp htend

private lemma exists_subseq_tendstoL1loc_fin {K : ℕ} {En : Fin K → ℕ → Set (E d)}
    (hmeas : ∀ k n, MeasurableSet (En k n)) {C₀ : ℝ} (hvol : ∀ k n, volume (En k n) ≤ ENNReal.ofReal C₀)
    {C : ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hmod : ∀ k n z, volume.real (symmDiff (En k n) (translate (En k n) z)) ≤ C * (‖z‖ + δ n)) :
    ∃ (φ : ℕ → ℕ) (A : Fin K → Set (E d)), StrictMono φ ∧ (∀ k, MeasurableSet (A k)) ∧
      ∀ k, TendstoL1loc (fun n => En k (φ n)) (A k) := by
  induction K with
  | zero =>
    exact ⟨id, Fin.elim0, strictMono_id, fun k => k.elim0, fun k => k.elim0⟩
  | succ K ih =>
    obtain ⟨φ₁, A₁, hφ₁, hA₁, hconv₁⟩ := ih
      (fun k n => hmeas k.castSucc n)
      (fun k n => hvol k.castSucc n)
      (fun k n z => hmod k.castSucc n z)
    obtain ⟨φ₂, Alast, hφ₂, hAlast, hconvlast⟩ := exists_subseq_tendstoL1loc
      (En := fun n => En (Fin.last K) (φ₁ n))
      (fun n => hmeas (Fin.last K) (φ₁ n))
      (fun n => hvol (Fin.last K) (φ₁ n))
      (hδ.comp hφ₁.tendsto_atTop)
      (fun n z => hmod (Fin.last K) (φ₁ n) z)
    refine ⟨φ₁ ∘ φ₂, Fin.lastCases Alast A₁, hφ₁.comp hφ₂, ?_, ?_⟩
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · simpa using hAlast
      · intro i; simpa using hA₁ i
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · simpa using hconvlast
      · intro i
        simpa using (hconv₁ i).comp hφ₂.tendsto_atTop

private lemma exists_cluster_subseq {J : ℕ} (x : Fin J → ℕ → E d) :
    ∃ (φ : ℕ → ℕ) (K : ℕ) (y : Fin K → ℕ → E d) (ρ : ℝ),
      StrictMono φ ∧ 0 < ρ ∧
      (∀ k l, k ≠ l → Tendsto (fun m => ‖y k m - y l m‖) atTop atTop) ∧
      ∀ m (i : Fin J), ∃ k : Fin K, ‖x i (φ m) - y k m‖ < ρ := by
  let f : ℕ → (Fin J × Fin J → ℝ≥0∞) := fun m p => ENNReal.ofReal ‖x p.1 m - x p.2 m‖
  obtain ⟨L, -, φ, hφ, hL⟩ := isCompact_univ.tendsto_subseq (x := f) (fun _ => mem_univ _)
  have hL_pair : ∀ i j : Fin J,
      Tendsto (fun m => ENNReal.ofReal ‖x i (φ m) - x j (φ m)‖) atTop (𝓝 (L (i, j))) := by
    intro i j
    exact (tendsto_pi_nhds.mp hL) (i, j)
  -- Equivalence relation: L (i, j) ≠ ⊤
  let r : Fin J → Fin J → Prop := fun i j => L (i, j) ≠ ⊤
  have hr_refl : ∀ i, r i i := by
    intro i
    have h0 : L (i, i) = 0 := tendsto_nhds_unique (hL_pair i i) (by simp [tendsto_const_nhds])
    simp [r, h0]
  have hr_symm : ∀ {i j}, r i j → r j i := by
    intro i j hij
    have heq : L (j, i) = L (i, j) := by
      refine tendsto_nhds_unique (hL_pair j i) ?_
      simpa only [norm_sub_rev] using hL_pair i j
    simpa [r, heq] using hij
  have hr_trans : ∀ {i j k}, r i j → r j k → r i k := by
    intro i j k hij hjk
    have htri : ∀ m, ENNReal.ofReal ‖x i (φ m) - x k (φ m)‖ ≤
        ENNReal.ofReal ‖x i (φ m) - x j (φ m)‖ + ENNReal.ofReal ‖x j (φ m) - x k (φ m)‖ := by
      intro m
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    have hle : L (i, k) ≤ L (i, j) + L (j, k) :=
      le_of_tendsto_of_tendsto (hL_pair i k) ((hL_pair i j).add (hL_pair j k))
        (Eventually.of_forall htri)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hij, hjk⟩) hle
  let s : Setoid (Fin J) := ⟨r, ⟨hr_refl, fun h => hr_symm h, fun h1 h2 => hr_trans h1 h2⟩⟩
  letI : Fintype (Quotient s) := Fintype.ofFinite (Quotient s)
  let K : ℕ := Fintype.card (Quotient s)
  let e : Fin K ≃ Quotient s := (Fintype.equivFin (Quotient s)).symm
  let rep : Fin K → Fin J := fun k => (e k).out
  let y : Fin K → ℕ → E d := fun k m => x (rep k) (φ m)
  have hsep : ∀ k l : Fin K, k ≠ l → Tendsto (fun m => ‖y k m - y l m‖) atTop atTop := by
    intro k l hkl
    have htop : L (rep k, rep l) = ⊤ := by
      by_contra hne
      have hrel : s.r (rep k) (rep l) := hne
      have hq : (⟦rep k⟧ : Quotient s) = ⟦rep l⟧ := Quotient.sound hrel
      rw [Quotient.out_eq, Quotient.out_eq] at hq
      exact hkl (e.injective hq)
    rw [tendsto_atTop_atTop]
    intro M
    have hev : ∀ᶠ m in atTop, ENNReal.ofReal M < ENNReal.ofReal ‖y k m - y l m‖ := by
      have hmem : Set.Ioi (ENNReal.ofReal M) ∈ 𝓝 (⊤ : ℝ≥0∞) := Ioi_mem_nhds ENNReal.ofReal_lt_top
      have hconv := hL_pair (rep k) (rep l)
      rw [htop] at hconv
      exact hconv.eventually hmem
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun m hm => ?_⟩
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hlt.le) (hN m hm)
  -- Uniform bound for each i to its representative
  have hbdd_i : ∀ i : Fin J, ∃ B : ℝ, 0 ≤ B ∧ ∀ m, ‖x i (φ m) - y (e.symm ⟦i⟧) m‖ ≤ B := by
    intro i
    let k := e.symm ⟦i⟧
    have hrel : L (i, rep k) ≠ ⊤ := by
      have hq : (⟦i⟧ : Quotient s) = ⟦rep k⟧ := by
        simp [rep, k, Quotient.out_eq]
      exact Quotient.exact hq
    have hlt : L (i, rep k) < L (i, rep k) + 1 := ENNReal.lt_add_right hrel one_ne_zero
    have hev := (hL_pair i (rep k)).eventually (Iio_mem_nhds hlt)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hne_top : L (i, rep k) + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hrel, ENNReal.one_ne_top⟩
    let B : ℝ := max (L (i, rep k) + 1).toReal
      (∑ m ∈ Finset.range N, ‖x i (φ m) - y k m‖)
    refine ⟨B, le_trans ENNReal.toReal_nonneg (le_max_left _ _), fun m => ?_⟩
    by_cases hm : N ≤ m
    · refine le_trans ?_ (le_max_left _ _)
      have hle := (hN m hm).le
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hne_top hle
    · refine le_trans ?_ (le_max_right _ _)
      have hm_lt : m < N := Nat.lt_of_not_ge hm
      exact Finset.single_le_sum (f := fun j => ‖x i (φ j) - y k j‖)
        (fun j _ => norm_nonneg _) (Finset.mem_range.mpr hm_lt)
  choose B hB_nonneg hB using hbdd_i
  let ρ : ℝ := 1 + ∑ i : Fin J, B i
  have hρ_pos : 0 < ρ := by
    have : 0 ≤ ∑ i : Fin J, B i := Finset.sum_nonneg fun i _ => hB_nonneg i
    linarith
  refine ⟨φ, K, y, ρ, hφ, hρ_pos, hsep, fun m i => ⟨e.symm ⟦i⟧, ?_⟩⟩
  have hle : B i ≤ ∑ j : Fin J, B j :=
    Finset.single_le_sum (fun j _ => hB_nonneg j) (Finset.mem_univ i)
  linarith [hB i m]

/-! ### Concentration -/

/-- No loss of mass: up to a small part the sets stay in balls of a fixed radius. -/
theorem concentration [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d)
    (hiso : IsoperimetricInequality d) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hRpos : ∀ n, 0 < R n)
    {En : ℕ → Set (E d)} (hopen : ∀ n, IsOpen (En n)) (hvol : ∀ n, volume (En n) = 1)
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, excess γ (dilate (R n) (En n))
      ≤ (surfaceConst γ d * (perimeter (unitBall d)).toReal + ε) * R n ^ (d - 1)) :
    ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, ∀ᶠ n in atTop, ∃ y : E d, 1 - δ ≤ volume.real (En n ∩ Metric.ball y ρ) := by
  intro δ hδ
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨0, Eventually.of_forall fun n => ⟨0, ?_⟩⟩
    have : 0 ≤ volume.real (En n ∩ Metric.ball 0 0) := ENNReal.toReal_nonneg
    linarith
  push Not at hδ1
  by_contra hcontra
  push Not at hcontra
  -- For each m, there are arbitrarily large n where every ball of radius m has mass < 1 - δ
  have hfreq : ∀ m N : ℕ, ∃ n ≥ N, ∀ y : E d, volume.real (En n ∩ Metric.ball y (m : ℝ)) < 1 - δ := by
    intro m N
    obtain ⟨n, hn, hy⟩ := Filter.frequently_atTop.mp (hcontra (m : ℝ)) N
    exact ⟨n, hn, hy⟩
  choose next_n hnext_ge hnext_lt using hfreq
  let φ₀ : ℕ → ℕ := Nat.rec (next_n 0 0) (fun m prev => next_n (m + 1) (prev + 1))
  have hφ₀_strict : StrictMono φ₀ := strictMono_nat_of_lt_succ fun m => by
    have := hnext_ge (m + 1) (φ₀ m + 1)
    change φ₀ m < next_n (m + 1) (φ₀ m + 1)
    omega
  have hφ₀_lt : ∀ m (y : E d), volume.real (En (φ₀ m) ∩ Metric.ball y (m : ℝ)) < 1 - δ := by
    intro m y
    cases m with
    | zero => exact hnext_lt 0 0 y
    | succ m => exact hnext_lt (m + 1) (φ₀ m + 1) y
  -- Constants
  have hd1 : 1 ≤ d := by omega
  have hs_pos : 0 < surfaceConst γ d := surfaceConst_pos hd hγ
  have hPB_pos : 0 < (perimeter (unitBall d)).toReal := by
    have h1 := perimeter_unitBall_ge hd1
    have h2 := unitRadius_pos hd1
    have h3 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (div_pos h3 h2) h1
  let s := surfaceConst γ d
  let PB := (perimeter (unitBall d)).toReal
  let M₀ : ℝ := s * PB + 1
  have hM₀_pos : 0 < M₀ := by positivity
  obtain ⟨C_mod, hC_mod_pos, hmod_thm⟩ := translation_modulus (d := d) hd hγ
  obtain ⟨C_ld, hC_ld_pos, hld_thm⟩ := low_density_mass (d := d) hd1
  -- Drop finitely many terms so that the M₀ excess bound holds for all m
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hφ₀_strict.tendsto_atTop.eventually (hlim 1 zero_lt_one))
  let φ₁ : ℕ → ℕ := fun m => φ₀ (m + N₀)
  have hφ₁_strict : StrictMono φ₁ := hφ₀_strict.comp (fun _ _ h => Nat.add_lt_add_right h N₀)
  have hM₀_all : ∀ m, excess γ (dilate (R (φ₁ m)) (En (φ₁ m))) ≤ M₀ * R (φ₁ m) ^ (d - 1) :=
    fun m => hN₀ (m + N₀) (Nat.le_add_left N₀ m)
  have hne_all : ∀ n, (En n).Nonempty := by
    intro n
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hv := hvol n
    rw [h, measure_empty] at hv
    exact zero_ne_one hv
  have hvol_ne_top : ∀ n, volume (En n) ≠ ⊤ := fun n => by rw [hvol n]; exact ENNReal.one_ne_top
  have hvol_real : ∀ n, volume.real (En n) = 1 := fun n => by simp [Measure.real, hvol n]
  have hmod_all : ∀ m (z : E d),
      volume.real (symmDiff (En (φ₁ m)) (translate (En (φ₁ m)) z)) ≤
        C_mod * M₀ * (‖z‖ + 1 / R (φ₁ m)) :=
    fun m z => hmod_thm (R (φ₁ m)) (En (φ₁ m)) M₀ (hRpos (φ₁ m)) (hopen (φ₁ m)) (hne_all (φ₁ m))
      (hvol_ne_top (φ₁ m)) (hM₀_all m) z
  -- Choose ℓ > 0 small
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hpow_lt : (1 - δ / 4) ^ (1 / (d : ℝ)) < 1 :=
    Real.rpow_lt_one (by linarith) (by linarith) hp_pos
  have hpow_pos : 0 < (1 - δ / 4) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  let η : ℝ := 1 - (1 - δ / 4) ^ (1 / (d : ℝ))
  have hη_pos : 0 < η := by linarith
  have hη_lt : η < 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  let ℓ : ℝ := η / (2 * C_ld * C_mod * M₀ * Real.sqrt d)
  have hℓ_pos : 0 < ℓ := by positivity
  have hCℓ_eq : C_ld * C_mod * M₀ * Real.sqrt d * ℓ = η / 2 := by
    simp only [ℓ]
    field_simp [hC_ld_pos.ne', hC_mod_pos.ne', hM₀_pos.ne', hsqrt_pos.ne']
    all_goals ring
  -- Apply low_density_mass to each En (φ₁ m)
  have hZ_exists : ∀ m, ∃ Z : Finset (Fin d → ℤ), (Z.card : ℝ) * ℓ ^ d ≤ 2 ∧
      volume.real (En (φ₁ m) \ ⋃ z ∈ Z, gridCube ℓ z) ≤
        C_ld * (C_mod * M₀ * (Real.sqrt d * ℓ + 1 / R (φ₁ m))) := by
    intro m
    obtain ⟨Z, hZc, hZv⟩ := hld_thm (En (φ₁ m)) (hopen (φ₁ m)).measurableSet (hvol_ne_top (φ₁ m))
      (C_mod * M₀ * (Real.sqrt d * ℓ + 1 / R (φ₁ m))) ℓ hℓ_pos (fun z hz => by
        refine (hmod_all m z).trans ?_
        exact mul_le_mul_of_nonneg_left (add_le_add hz le_rfl) (by positivity))
    rw [hvol_real (φ₁ m), mul_one] at hZc
    exact ⟨Z, hZc, hZv⟩
  choose Z hZ_card hZ_rem using hZ_exists
  -- Pigeonhole on Z.card ≤ ⌊2 / ℓ^d⌋₊
  let Jmax : ℕ := ⌊2 / ℓ ^ d⌋₊
  have hZ_le : ∀ m, (Z m).card ≤ Jmax := by
    intro m
    refine Nat.le_floor ?_
    exact (le_div_iff₀ (pow_pos hℓ_pos d)).mpr (hZ_card m)
  obtain ⟨j0, hj0_inf⟩ := Finite.exists_infinite_fiber
    (fun m : ℕ => (⟨(Z m).card, Nat.lt_succ_of_le (hZ_le m)⟩ : Fin (Jmax + 1)))
  let S_card : Set ℕ := {m | (Z m).card = j0.1}
  have hS_card_inf : S_card.Infinite := by
    refine (Set.infinite_coe_iff.mp hj0_inf).mono ?_
    intro m hm
    exact congrArg Fin.val (Set.mem_singleton_iff.mp hm)
  let φ₂ : ℕ → ℕ := Nat.nth (· ∈ S_card)
  have hφ₂_strict : StrictMono φ₂ := Nat.nth_strictMono hS_card_inf
  have hZ_const : ∀ m, (Z (φ₂ m)).card = j0.1 := fun m => Nat.nth_mem_of_infinite hS_card_inf m
  -- Enumerate Z (φ₂ m) and cluster corners
  let J' : ℕ := j0.1
  let enumZ : ℕ → Fin J' → (Fin d → ℤ) :=
    fun m i => (((Z (φ₂ m)).equivFinOfCardEq (hZ_const m)).symm i).1
  let corners : Fin J' → ℕ → E d := fun i m => ofCoords (fun j => ℓ * enumZ m i j)
  obtain ⟨φ₃, K, y, ρ₀, hφ₃_strict, hρ₀_pos, hy_sep, hcluster⟩ := exists_cluster_subseq corners
  let ρ₁ : ℝ := ρ₀ + Real.sqrt d * ℓ
  -- Extract L¹_loc limits for all K translated profiles
  let φ_pre : ℕ → ℕ := fun m => φ₁ (φ₂ (φ₃ m))
  have hφ_pre_strict : StrictMono φ_pre := hφ₁_strict.comp (hφ₂_strict.comp hφ₃_strict)
  have hR_inv : Tendsto (fun m => 1 / R (φ_pre m)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (hR.comp hφ_pre_strict.tendsto_atTop)
  obtain ⟨φ₄, A, hφ₄_strict, hA_meas, hA_conv⟩ := exists_subseq_tendstoL1loc_fin
    (En := fun k m => translate (En (φ_pre m)) (-(y k m)))
    (fun k m => (isOpen_translate (hopen (φ_pre m)) _).measurableSet)
    (C₀ := 1)
    (fun k m => by rw [volume_translate, hvol, ENNReal.ofReal_one])
    (C := C_mod * M₀)
    hR_inv
    (fun k m z => by
      rw [volume_real_symmDiff_translate_shift]
      exact hmod_all (φ₂ (φ₃ m)) z)
  let ψ : ℕ → ℕ := fun m => φ_pre (φ₄ m)
  have hψ_strict : StrictMono ψ := hφ_pre_strict.comp hφ₄_strict
  let y' : Fin K → ℕ → E d := fun k m => y k (φ₄ m)
  have hy'_sep : ∀ k l, k ≠ l → Tendsto (fun m => ‖y' k m - y' l m‖) atTop atTop :=
    fun k l hkl => (hy_sep k l hkl).comp hφ₄_strict.tendsto_atTop
  -- Lower bound on ∑ k, volume.real (A k)
  have hA_vol_le : ∀ k : Fin K, volume (A k) ≤ 1 := fun k =>
    (hA_conv k).volume_le (fun m => by rw [volume_translate, hvol])
  have hA_vol_ne_top : ∀ k : Fin K, volume (A k) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hA_vol_le k)
  have hcover_m : ∀ m,
      1 ≤ C_ld * (C_mod * M₀ * (Real.sqrt d * ℓ + 1 / R (ψ m))) +
        ∑ k : Fin K, volume.real (translate (En (ψ m)) (-(y' k m)) ∩ Metric.ball 0 ρ₁) := by
    intro m
    let m' := φ₂ (φ₃ (φ₄ m))
    have hE_sub : En (ψ m) ⊆
        (En (ψ m) \ ⋃ z ∈ Z m', gridCube ℓ z) ∪
          ⋃ k ∈ (Finset.univ : Finset (Fin K)), (En (ψ m) ∩ Metric.ball (y' k m) ρ₁) := by
      intro x hx
      by_cases hxU : x ∈ ⋃ z ∈ Z m', gridCube ℓ z
      · right
        rcases Set.mem_iUnion₂.mp hxU with ⟨z, hz, hxz⟩
        let i : Fin J' := (Z m').equivFinOfCardEq (hZ_const (φ₃ (φ₄ m))) ⟨z, hz⟩
        have hzi : enumZ (φ₃ (φ₄ m)) i = z := by
          simp [enumZ, i, m']
        obtain ⟨k, hk⟩ := hcluster (φ₄ m) i
        refine Set.mem_biUnion (Finset.mem_univ k) ⟨hx, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 : ‖x - corners i (φ₃ (φ₄ m))‖ ≤ Real.sqrt d * ℓ := by
          simpa [corners, hzi] using gridCube_norm_sub_corner_le hℓ_pos hxz
        calc ‖x - y' k m‖
            ≤ ‖x - corners i (φ₃ (φ₄ m))‖ + ‖corners i (φ₃ (φ₄ m)) - y' k m‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < Real.sqrt d * ℓ + ρ₀ := add_lt_add_of_le_of_lt h1 hk
          _ = ρ₁ := add_comm _ _
      · exact Or.inl ⟨hx, hxU⟩
    have hne1 : volume (En (ψ m) \ ⋃ z ∈ Z m', gridCube ℓ z) ≠ ⊤ :=
      ne_top_of_le_ne_top (hvol_ne_top (ψ m)) (measure_mono Set.diff_subset)
    have hne2 : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        volume (En (ψ m) ∩ Metric.ball (y' k m) ρ₁) ≠ ⊤ := fun k _ =>
      ne_top_of_le_ne_top (hvol_ne_top (ψ m)) (measure_mono Set.inter_subset_left)
    have hneU : volume (⋃ k ∈ (Finset.univ : Finset (Fin K)),
        (En (ψ m) ∩ Metric.ball (y' k m) ρ₁)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr hne2) (measure_biUnion_finset_le _ _)
    calc (1 : ℝ) = volume.real (En (ψ m)) := (hvol_real (ψ m)).symm
      _ ≤ volume.real ((En (ψ m) \ ⋃ z ∈ Z m', gridCube ℓ z) ∪
            ⋃ k ∈ (Finset.univ : Finset (Fin K)), (En (ψ m) ∩ Metric.ball (y' k m) ρ₁)) :=
          volume_real_mono hE_sub (ENNReal.add_ne_top.mpr ⟨hne1, hneU⟩ |> fun h =>
            ne_top_of_le_ne_top h (measure_union_le _ _))
      _ ≤ volume.real (En (ψ m) \ ⋃ z ∈ Z m', gridCube ℓ z) +
            volume.real (⋃ k ∈ (Finset.univ : Finset (Fin K)),
              (En (ψ m) ∩ Metric.ball (y' k m) ρ₁)) :=
          volume_real_union_le hne1 hneU
      _ ≤ C_ld * (C_mod * M₀ * (Real.sqrt d * ℓ + 1 / R (ψ m))) +
            ∑ k : Fin K, volume.real (En (ψ m) ∩ Metric.ball (y' k m) ρ₁) :=
          add_le_add (hZ_rem m') (volume_real_biUnion_finset_le Finset.univ _ hne2)
      _ = C_ld * (C_mod * M₀ * (Real.sqrt d * ℓ + 1 / R (ψ m))) +
            ∑ k : Fin K, volume.real (translate (En (ψ m)) (-(y' k m)) ∩ Metric.ball 0 ρ₁) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← volume_real_translate _ (-(y' k m)), translate_inter_ball]
  have hsum_A_ge : 1 - η / 2 ≤ ∑ k : Fin K, volume.real (A k) := by
    have ht1 : Tendsto (fun m => C_ld * (C_mod * M₀ * (Real.sqrt d * ℓ + 1 / R (ψ m))))
        atTop (𝓝 (C_ld * (C_mod * M₀ * (Real.sqrt d * ℓ + 0)))) := by
      have hinv : Tendsto (fun m => 1 / R (ψ m)) atTop (𝓝 0) :=
        hR_inv.comp hφ₄_strict.tendsto_atTop
      exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.add hinv))
    have ht2 : Tendsto (fun m =>
          ∑ k : Fin K, volume.real (translate (En (ψ m)) (-(y' k m)) ∩ Metric.ball 0 ρ₁))
        atTop (𝓝 (∑ k : Fin K, volume.real (A k ∩ Metric.ball 0 ρ₁))) :=
      tendsto_finset_sum Finset.univ fun k _ => (hA_conv k).tendsto_volume_real_inter_ball ρ₁
    have hlim_le : 1 ≤ C_ld * (C_mod * M₀ * (Real.sqrt d * ℓ + 0)) +
        ∑ k : Fin K, volume.real (A k ∩ Metric.ball 0 ρ₁) :=
      ge_of_tendsto (ht1.add ht2) (Eventually.of_forall hcover_m)
    have hsimp : C_ld * (C_mod * M₀ * (Real.sqrt d * ℓ + 0)) = η / 2 := by
      rw [← hCℓ_eq]; ring
    have hball_le : ∑ k : Fin K, volume.real (A k ∩ Metric.ball 0 ρ₁) ≤
        ∑ k : Fin K, volume.real (A k) :=
      Finset.sum_le_sum fun k _ => volume_real_mono Set.inter_subset_left (hA_vol_ne_top k)
    linarith
  -- Apply profiles_core for every ε > 0
  have hprof : ∀ ε : ℝ, 0 < ε →
      (∀ k, perimeter (A k) ≠ ⊤) ∧ s * ∑ k, (perimeter (A k)).toReal ≤ s * PB + ε := by
    intro ε hε
    obtain ⟨Nε, hNε⟩ := eventually_atTop.mp (hψ_strict.tendsto_atTop.eventually (hlim ε hε))
    have hshift : Tendsto (fun m => m + Nε) atTop atTop := tendsto_add_atTop_nat Nε
    exact profiles_core hd hγ hDG
      (hR.comp (hψ_strict.tendsto_atTop.comp hshift))
      (fun m => hRpos (ψ (m + Nε)))
      (fun m => hopen (ψ (m + Nε)))
      (fun m => hne_all (ψ (m + Nε)))
      (C₀ := 1)
      (fun m => by rw [hvol, ENNReal.ofReal_one])
      (M := s * PB + ε)
      (fun m => hNε (m + Nε) (Nat.le_add_left Nε m))
      (fun k m => y' k (m + Nε))
      (fun k l hkl => (hy'_sep k l hkl).comp hshift)
      A hA_meas
      (fun k => (hA_conv k).comp hshift)
  have hper_ne_top : ∀ k, perimeter (A k) ≠ ⊤ := (hprof 1 zero_lt_one).1
  have hper_sum_le : ∑ k : Fin K, (perimeter (A k)).toReal ≤ PB := by
    have hmul : s * ∑ k : Fin K, (perimeter (A k)).toReal ≤ s * PB :=
      le_of_forall_pos_le_add fun ε hε => (hprof ε hε).2
    exact le_of_mul_le_mul_left hmul hs_pos
  -- Isoperimetric inequality on each A k
  let v : Fin K → ℝ := fun k => volume.real (A k)
  have hv_nonneg : ∀ k, 0 ≤ v k := fun _ => ENNReal.toReal_nonneg
  have hsum_rpow_le : ∑ k : Fin K, (v k) ^ (1 - 1 / (d : ℝ)) ≤ 1 := by
    have h1 : ∀ k : Fin K, PB * (v k) ^ (1 - 1 / (d : ℝ)) ≤ (perimeter (A k)).toReal := by
      intro k
      have hisok := hiso.1 (A k) (hA_meas k) (hA_vol_ne_top k)
      have hreal := ENNReal.toReal_mono (hper_ne_top k) hisok
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
    have h2 : PB * ∑ k : Fin K, (v k) ^ (1 - 1 / (d : ℝ)) ≤ PB * 1 := by
      rw [Finset.mul_sum, mul_one]
      exact (Finset.sum_le_sum fun k _ => h1 k).trans hper_sum_le
    exact le_of_mul_le_mul_left h2 hPB_pos
  -- Extract the largest profile k*
  have hK_pos : 0 < K := by
    by_contra hK0
    have hKeq : K = 0 := by omega
    subst hKeq
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum_A_ge
    linarith
  have huniv_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩
  obtain ⟨kstar, -, hkstar⟩ := Finset.exists_max_image Finset.univ v huniv_ne
  let vstar := v kstar
  have hvstar_nonneg : 0 ≤ vstar := hv_nonneg kstar
  have hsum_le_vstar : 1 - η / 2 ≤ vstar ^ (1 / (d : ℝ)) := by
    calc 1 - η / 2
        ≤ ∑ k : Fin K, v k := hsum_A_ge
      _ ≤ ∑ k : Fin K, vstar ^ (1 / (d : ℝ)) * (v k) ^ (1 - 1 / (d : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hvk : v k = 0
          · rw [hvk]
            exact mul_nonneg (Real.rpow_nonneg hvstar_nonneg _) (Real.rpow_nonneg le_rfl _)
          · have hvk_pos : 0 < v k := lt_of_le_of_ne (hv_nonneg k) (Ne.symm hvk)
            have hexp : (1 : ℝ) / (d : ℝ) + (1 - 1 / (d : ℝ)) = 1 := by ring
            calc v k = (v k) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ = (v k) ^ (1 / (d : ℝ) + (1 - 1 / (d : ℝ))) := by rw [hexp]
              _ = (v k) ^ (1 / (d : ℝ)) * (v k) ^ (1 - 1 / (d : ℝ)) :=
                  Real.rpow_add hvk_pos _ _
              _ ≤ vstar ^ (1 / (d : ℝ)) * (v k) ^ (1 - 1 / (d : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hvk_pos.le (hkstar k (Finset.mem_univ k)) hp_pos.le)
                    (Real.rpow_nonneg hvk_pos.le _)
      _ = vstar ^ (1 / (d : ℝ)) * ∑ k : Fin K, (v k) ^ (1 - 1 / (d : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ vstar ^ (1 / (d : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hsum_rpow_le (Real.rpow_nonneg hvstar_nonneg _)
      _ = vstar ^ (1 / (d : ℝ)) := mul_one _
  have hvstar_ge : 1 - δ / 4 ≤ vstar := by
    have hpow_le : (1 - δ / 4) ^ (1 / (d : ℝ)) ≤ vstar ^ (1 / (d : ℝ)) := by
      have : (1 - δ / 4) ^ (1 / (d : ℝ)) = 1 - η := by dsimp only [η]; ring
      linarith
    have hraised := Real.rpow_le_rpow hpow_pos.le hpow_le hd_pos.le
    rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul hvstar_nonneg,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one, Real.rpow_one] at hraised
    exact hraised
  -- Find ρ' : ℕ with volume.real (A kstar ∩ ball 0 ρ') ≥ 1 - δ / 2
  have hball_tend := tendsto_volume_real_inter_ball_nat (hA_vol_ne_top kstar)
  obtain ⟨ρ', hρ'⟩ := eventually_atTop.mp (hball_tend.eventually
    (Ioi_mem_nhds (show 1 - δ / 2 < vstar by linarith)))
  have hA_ball : 1 - δ / 2 < volume.real (A kstar ∩ Metric.ball 0 (ρ' : ℝ)) := hρ' ρ' le_rfl
  -- Contradict the choice of φ₀
  have hE_ball_tend : Tendsto (fun m => volume.real (En (ψ m) ∩ Metric.ball (y' kstar m) (ρ' : ℝ)))
      atTop (𝓝 (volume.real (A kstar ∩ Metric.ball 0 (ρ' : ℝ)))) := by
    have heq : (fun m => volume.real (En (ψ m) ∩ Metric.ball (y' kstar m) (ρ' : ℝ))) =
        fun m => volume.real (translate (En (ψ m)) (-(y' kstar m)) ∩ Metric.ball 0 (ρ' : ℝ)) := by
      ext m
      rw [← volume_real_translate _ (-(y' kstar m)), translate_inter_ball]
    rw [heq]
    exact (hA_conv kstar).tendsto_volume_real_inter_ball (ρ' : ℝ)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hE_ball_tend.eventually
    (Ioi_mem_nhds (show 1 - δ < volume.real (A kstar ∩ Metric.ball 0 (ρ' : ℝ)) by linarith)))
  let m := max M₁ ρ'
  have hgt : 1 - δ < volume.real (En (ψ m) ∩ Metric.ball (y' kstar m) (ρ' : ℝ)) :=
    hM₁ m (le_max_left _ _)
  -- Note ψ m = φ₀ (φ₂ (φ₃ (φ₄ m)) + N₀) and ρ' ≤ m ≤ φ₂ (φ₃ (φ₄ m)) + N₀
  let idx := φ₂ (φ₃ (φ₄ m)) + N₀
  have hidx_ge : ρ' ≤ idx := by
    have h1 : m ≤ φ₂ (φ₃ (φ₄ m)) := (hφ₂_strict.comp (hφ₃_strict.comp hφ₄_strict)).id_le m
    have h2 : ρ' ≤ m := le_max_right _ _
    omega
  have hlt : volume.real (En (ψ m) ∩ Metric.ball (y' kstar m) (ρ' : ℝ)) < 1 - δ := by
    have hsub : En (ψ m) ∩ Metric.ball (y' kstar m) (ρ' : ℝ) ⊆
        En (φ₀ idx) ∩ Metric.ball (y' kstar m) (idx : ℝ) :=
      Set.inter_subset_inter_right _ (Metric.ball_subset_ball (Nat.cast_le.mpr hidx_ge))
    have hle : volume.real (En (ψ m) ∩ Metric.ball (y' kstar m) (ρ' : ℝ)) ≤
        volume.real (En (φ₀ idx) ∩ Metric.ball (y' kstar m) (idx : ℝ)) :=
      volume_real_mono hsub
        (ne_top_of_le_ne_top (hvol_ne_top (φ₀ idx)) (measure_mono Set.inter_subset_left))
    exact lt_of_le_of_lt hle (hφ₀_lt idx (y' kstar m))
  linarith

/-! ### Compactness -/

private lemma compactness_subseq [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d)
    (hiso : IsoperimetricInequality d) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hRpos : ∀ n, 0 < R n)
    {En : ℕ → Set (E d)} (hopen : ∀ n, IsOpen (En n)) (hvol : ∀ n, volume (En n) = 1)
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, excess γ (dilate (R n) (En n))
      ≤ (surfaceConst γ d * (perimeter (unitBall d)).toReal + ε) * R n ^ (d - 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => ⨅ y : E d, volume (symmDiff (En (φ n)) (translate (unitBall d) y)))
        atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        surfaceConst γ d * (perimeter (unitBall d)).toReal - ε ≤
          excess γ (dilate (R (φ n)) (En (φ n))) / R (φ n) ^ (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hs_pos : 0 < surfaceConst γ d := surfaceConst_pos hd hγ
  have hPB_lt_top : perimeter (unitBall d) < ⊤ := perimeter_unitBall_lt_top hd1
  have hne_all : ∀ n, (En n).Nonempty := by
    intro n
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hv := hvol n
    rw [h, measure_empty] at hv
    exact zero_ne_one hv
  have hvol_ne_top : ∀ n, volume (En n) ≠ ⊤ := fun n => by rw [hvol n]; exact ENNReal.one_ne_top
  have hvol_real : ∀ n, volume.real (En n) = 1 := fun n => by simp [Measure.real, hvol n]
  -- Step 1: concentration with δ = 1/4 gives a center sequence y n
  obtain ⟨ρ₀, hρ₀_ev⟩ := concentration hd hγ hDG hiso hR hRpos hopen hvol hlim (1 / 4) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hρ₀_ev
  have hy_ex : ∀ n, ∃ y : E d, N₀ ≤ n → 3 / 4 ≤ volume.real (En n ∩ Metric.ball y ρ₀) := by
    intro n
    by_cases hn : N₀ ≤ n
    · obtain ⟨y, hy⟩ := hN₀ n hn
      exact ⟨y, fun _ => by linarith⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose y hy using hy_ex
  -- Tightness around y n
  have htight : ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, ∀ᶠ n in atTop,
      1 - δ ≤ volume.real (translate (En n) (-(y n)) ∩ Metric.ball 0 ρ) := by
    intro δ hδ
    let δ' := min δ (1 / 8)
    have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
    obtain ⟨ρ₁, hρ₁_ev⟩ := concentration hd hγ hDG hiso hR hRpos hopen hvol hlim δ' hδ'_pos
    refine ⟨ρ₀ + 2 * ρ₁, ?_⟩
    filter_upwards [eventually_ge_atTop N₀, hρ₁_ev] with n hn ⟨y', hy'⟩
    have hyn := hy n hn
    -- The two sets En n ∩ ball (y n) ρ₀ and En n ∩ ball y' ρ₁ must intersect
    have hinter : ((En n ∩ Metric.ball (y n) ρ₀) ∩ (En n ∩ Metric.ball y' ρ₁)).Nonempty := by
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hdisj' : Disjoint (En n ∩ Metric.ball (y n) ρ₀) (En n ∩ Metric.ball y' ρ₁) :=
        Set.disjoint_iff_inter_eq_empty.mpr hdisj
      have hmeas2 : MeasurableSet (En n ∩ Metric.ball y' ρ₁) :=
        (hopen n).measurableSet.inter Metric.isOpen_ball.measurableSet
      have hsum : volume (En n ∩ Metric.ball (y n) ρ₀) + volume (En n ∩ Metric.ball y' ρ₁) ≤
          volume (En n) := by
        rw [← measure_union hdisj' hmeas2]
        exact measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      have hne1 : volume (En n ∩ Metric.ball (y n) ρ₀) ≠ ⊤ :=
        ne_top_of_le_ne_top (hvol_ne_top n) (measure_mono Set.inter_subset_left)
      have hne2 : volume (En n ∩ Metric.ball y' ρ₁) ≠ ⊤ :=
        ne_top_of_le_ne_top (hvol_ne_top n) (measure_mono Set.inter_subset_left)
      have hsum_real : volume.real (En n ∩ Metric.ball (y n) ρ₀) +
          volume.real (En n ∩ Metric.ball y' ρ₁) ≤ 1 := by
        have := ENNReal.toReal_mono (hvol_ne_top n) hsum
        rwa [ENNReal.toReal_add hne1 hne2, hvol n, ENNReal.toReal_one] at this
      have hδ'_le : δ' ≤ 1 / 8 := min_le_right _ _
      linarith
    obtain ⟨x, ⟨_, hx0⟩, ⟨_, hx1⟩⟩ := hinter
    have hball_sub : Metric.ball y' ρ₁ ⊆ Metric.ball (y n) (ρ₀ + 2 * ρ₁) := by
      intro w hw
      rw [Metric.mem_ball] at hx0 hx1 hw ⊢
      have h1 : dist w (y n) ≤ dist w y' + dist y' x + dist x (y n) :=
        (dist_triangle w x (y n)).trans (add_le_add (dist_triangle w y' x) le_rfl)
      rw [dist_comm y' x] at h1
      linarith
    have hle : volume.real (En n ∩ Metric.ball y' ρ₁) ≤
        volume.real (En n ∩ Metric.ball (y n) (ρ₀ + 2 * ρ₁)) :=
      volume_real_mono (Set.inter_subset_inter_right _ hball_sub)
        (ne_top_of_le_ne_top (hvol_ne_top n) (measure_mono Set.inter_subset_left))
    rw [← volume_real_translate (En n ∩ Metric.ball (y n) (ρ₀ + 2 * ρ₁)) (-(y n)),
      translate_inter_ball] at hle
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    linarith
  -- Step 2: extract L¹_loc-convergent subsequence
  obtain ⟨C_mod, hC_mod_pos, hmod_thm⟩ := translation_modulus (d := d) hd hγ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim 1 zero_lt_one)
  let M₀ := surfaceConst γ d * (perimeter (unitBall d)).toReal + 1
  have hR_inv : Tendsto (fun n => 1 / R (n + N₁)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (hR.comp (tendsto_add_atTop_nat N₁))
  obtain ⟨φ', A, hφ'_strict, hA_meas, hA_conv⟩ := exists_subseq_tendstoL1loc
    (En := fun n => translate (En (n + N₁)) (-(y (n + N₁))))
    (fun n => (isOpen_translate (hopen (n + N₁)) _).measurableSet)
    (C₀ := 1)
    (fun n => by rw [volume_translate, hvol, ENNReal.ofReal_one])
    (C := C_mod * M₀)
    hR_inv
    (fun n z => by
      rw [volume_real_symmDiff_translate_shift]
      exact hmod_thm (R (n + N₁)) (En (n + N₁)) M₀ (hRpos _) (hopen _) (hne_all _)
        (hvol_ne_top _) (hN₁ (n + N₁) (Nat.le_add_left N₁ n)) z)
  let φ : ℕ → ℕ := fun n => φ' n + N₁
  have hφ_strict : StrictMono φ := fun a b hab => Nat.add_lt_add_right (hφ'_strict hab) N₁
  let F : ℕ → Set (E d) := fun n => translate (En (φ n)) (-(y (φ n)))
  have hF_conv : TendstoL1loc F A := hA_conv
  have hF_vol : ∀ n, volume (F n) = 1 := fun n => by simp [F, volume_translate, hvol]
  -- Step 3: volume A = 1 and global L¹ convergence
  have hA_vol_le : volume A ≤ 1 := hF_conv.volume_le (fun n => (hF_vol n).le)
  have hA_vol_ne_top : volume A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hA_vol_le
  have hA_tight : ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ,
      1 - δ ≤ volume.real (A ∩ Metric.ball 0 ρ) ∧
      ∀ᶠ n in atTop, 1 - δ ≤ volume.real (F n ∩ Metric.ball 0 ρ) := by
    intro δ hδ
    obtain ⟨ρ, hρ⟩ := htight δ hδ
    have hρ' : ∀ᶠ n in atTop, 1 - δ ≤ volume.real (F n ∩ Metric.ball 0 ρ) :=
      hφ_strict.tendsto_atTop.eventually hρ
    have hlim_ball : 1 - δ ≤ volume.real (A ∩ Metric.ball 0 ρ) :=
      ge_of_tendsto (hF_conv.tendsto_volume_real_inter_ball ρ) hρ'
    exact ⟨ρ, hlim_ball, hρ'⟩
  have hA_vol_real_ge : 1 ≤ volume.real A := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨ρ, hρA, _⟩ := hA_tight δ hδ
    have hle : volume.real (A ∩ Metric.ball 0 ρ) ≤ volume.real A :=
      volume_real_mono Set.inter_subset_left hA_vol_ne_top
    linarith
  have hA_vol : volume A = 1 := by
    apply le_antisymm hA_vol_le
    rw [← ENNReal.ofReal_toReal hA_vol_ne_top, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hA_vol_real_ge
  have hF_L1 : Tendsto (fun n => volume (symmDiff (F n) A)) atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun _ h => absurd h (not_lt_zero'), fun ε hε => ?_⟩
    by_cases hεtop : ε = ⊤
    · subst hεtop
      refine Eventually.of_forall fun n => lt_top_iff_ne_top.mpr ?_
      exact volume_symmDiff_ne_top (by rw [hF_vol n]; exact ENNReal.one_ne_top) hA_vol_ne_top
    · let δ : ℝ := ε.toReal / 4
      have hδ_pos : 0 < δ := div_pos (ENNReal.toReal_pos hε.ne' hεtop) (by norm_num)
      obtain ⟨ρ, hρA, hρF⟩ := hA_tight δ hδ_pos
      have hB_meas : MeasurableSet (Metric.ball (0 : E d) ρ) := Metric.isOpen_ball.measurableSet
      have hA_out : volume (A \ Metric.ball 0 ρ) ≤ ENNReal.ofReal δ := by
        have hsplit : volume (A ∩ Metric.ball 0 ρ) + volume (A \ Metric.ball 0 ρ) = volume A := by
          rw [← measure_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
            (hA_meas.diff hB_meas), Set.inter_union_diff]
        have hne1 : volume (A ∩ Metric.ball 0 ρ) ≠ ⊤ :=
          ne_top_of_le_ne_top hA_vol_ne_top (measure_mono Set.inter_subset_left)
        have hne2 : volume (A \ Metric.ball 0 ρ) ≠ ⊤ :=
          ne_top_of_le_ne_top hA_vol_ne_top (measure_mono Set.diff_subset)
        have hreal : volume.real (A ∩ Metric.ball 0 ρ) + volume.real (A \ Metric.ball 0 ρ) = 1 := by
          have := congrArg ENNReal.toReal hsplit
          simpa only [Measure.real, ENNReal.toReal_add hne1 hne2, hA_vol, ENNReal.toReal_one] using this
        have hle_real : volume.real (A \ Metric.ball 0 ρ) ≤ δ := by linarith
        rw [← ENNReal.ofReal_toReal hne2]
        exact ENNReal.ofReal_le_ofReal hle_real
      have hball_small : ∀ᶠ n in atTop,
          volume (symmDiff (F n) A ∩ Metric.ball 0 ρ) < ENNReal.ofReal δ :=
        (hF_conv ρ).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos))
      filter_upwards [hρF, hball_small] with n hFn hball
      have hF_meas : MeasurableSet (F n) := (isOpen_translate (hopen (φ n)) _).measurableSet
      have hF_ne_top : volume (F n) ≠ ⊤ := by rw [hF_vol n]; exact ENNReal.one_ne_top
      have hF_out : volume (F n \ Metric.ball 0 ρ) ≤ ENNReal.ofReal δ := by
        have hsplit : volume (F n ∩ Metric.ball 0 ρ) + volume (F n \ Metric.ball 0 ρ) = volume (F n) := by
          rw [← measure_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
            (hF_meas.diff hB_meas), Set.inter_union_diff]
        have hne1 : volume (F n ∩ Metric.ball 0 ρ) ≠ ⊤ :=
          ne_top_of_le_ne_top hF_ne_top (measure_mono Set.inter_subset_left)
        have hne2 : volume (F n \ Metric.ball 0 ρ) ≠ ⊤ :=
          ne_top_of_le_ne_top hF_ne_top (measure_mono Set.diff_subset)
        have hreal : volume.real (F n ∩ Metric.ball 0 ρ) + volume.real (F n \ Metric.ball 0 ρ) = 1 := by
          have := congrArg ENNReal.toReal hsplit
          simpa only [Measure.real, ENNReal.toReal_add hne1 hne2, hF_vol n, ENNReal.toReal_one] using this
        have hle_real : volume.real (F n \ Metric.ball 0 ρ) ≤ δ := by linarith
        rw [← ENNReal.ofReal_toReal hne2]
        exact ENNReal.ofReal_le_ofReal hle_real
      have hsub : symmDiff (F n) A ⊆
          (symmDiff (F n) A ∩ Metric.ball 0 ρ) ∪ (F n \ Metric.ball 0 ρ) ∪ (A \ Metric.ball 0 ρ) := by
        intro x hx
        by_cases hxb : x ∈ Metric.ball 0 ρ
        · exact Or.inl (Or.inl ⟨hx, hxb⟩)
        · rw [Set.mem_symmDiff] at hx
          rcases hx with ⟨hxF, _⟩ | ⟨hxA, _⟩
          · exact Or.inl (Or.inr ⟨hxF, hxb⟩)
          · exact Or.inr ⟨hxA, hxb⟩
      have hle : volume (symmDiff (F n) A) ≤
          ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ := by
        calc volume (symmDiff (F n) A)
            ≤ volume ((symmDiff (F n) A ∩ Metric.ball 0 ρ) ∪ (F n \ Metric.ball 0 ρ)) +
                volume (A \ Metric.ball 0 ρ) :=
              (measure_mono hsub).trans (measure_union_le _ _)
          _ ≤ volume (symmDiff (F n) A ∩ Metric.ball 0 ρ) + volume (F n \ Metric.ball 0 ρ) +
                volume (A \ Metric.ball 0 ρ) :=
              add_le_add (measure_union_le _ _) le_rfl
          _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ :=
              add_le_add (add_le_add hball.le hF_out) hA_out
      have hlt_eps : ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ < ε := by
        rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le, ← ENNReal.ofReal_add (by positivity) hδ_pos.le,
          ← ENNReal.ofReal_toReal hεtop]
        refine (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' hεtop)).mpr ?_
        have : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
        dsimp only [δ]
        linarith
      exact lt_of_le_of_lt hle hlt_eps
  -- Step 4: profiles_core (K = 1) + isoperimetric inequality identify A as a translate of unitBall d
  have hprof1 : ∀ ε : ℝ, 0 < ε →
      perimeter A ≠ ⊤ ∧
      surfaceConst γ d * (perimeter A).toReal ≤
        surfaceConst γ d * (perimeter (unitBall d)).toReal + ε := by
    intro ε hε
    obtain ⟨Nε, hNε⟩ := eventually_atTop.mp (hφ_strict.tendsto_atTop.eventually (hlim ε hε))
    have hshift : Tendsto (fun n => n + Nε) atTop atTop := tendsto_add_atTop_nat Nε
    have hp := profiles_core hd hγ hDG
      (hR.comp (hφ_strict.tendsto_atTop.comp hshift))
      (fun n => hRpos (φ (n + Nε)))
      (fun n => hopen (φ (n + Nε)))
      (fun n => hne_all (φ (n + Nε)))
      (C₀ := 1)
      (fun n => by rw [hvol, ENNReal.ofReal_one])
      (M := surfaceConst γ d * (perimeter (unitBall d)).toReal + ε)
      (fun n => hNε (n + Nε) (Nat.le_add_left Nε n))
      (K := 1)
      (fun _ n => y (φ (n + Nε)))
      (fun k l hkl => absurd (Subsingleton.elim k l) hkl)
      (fun _ => A)
      (fun _ => hA_meas)
      (fun _ => hF_conv.comp hshift)
    refine ⟨hp.1 0, ?_⟩
    simpa [Fin.sum_univ_one] using hp.2
  have hperA_ne_top : perimeter A ≠ ⊤ := (hprof1 1 zero_lt_one).1
  have hperA_le : perimeter A ≤ perimeter (unitBall d) := by
    have hmul : surfaceConst γ d * (perimeter A).toReal ≤
        surfaceConst γ d * (perimeter (unitBall d)).toReal :=
      le_of_forall_pos_le_add fun ε hε => (hprof1 ε hε).2
    have hreal : (perimeter A).toReal ≤ (perimeter (unitBall d)).toReal :=
      le_of_mul_le_mul_left hmul hs_pos
    exact (ENNReal.toReal_le_toReal hperA_ne_top hPB_lt_top.ne).mp hreal
  have hperA_ge : perimeter (unitBall d) ≤ perimeter A := by
    have h := hiso.1 A hA_meas hA_vol_ne_top
    simpa [hA_vol] using h
  have hperA_eq : perimeter A = perimeter (unitBall d) := le_antisymm hperA_le hperA_ge
  obtain ⟨y₀, hy₀⟩ := hiso.2 A hA_meas hA_vol hperA_eq
  -- Step 5: first limit + second lower bound along φ
  refine ⟨φ, hφ_strict, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF_L1 (fun _ => zero_le)
      (fun n => ?_)
    calc (⨅ w : E d, volume (symmDiff (En (φ n)) (translate (unitBall d) w)))
        ≤ volume (symmDiff (En (φ n)) (translate (unitBall d) (y₀ + y (φ n)))) :=
          iInf_le (fun w => volume (symmDiff (En (φ n)) (translate (unitBall d) w))) (y₀ + y (φ n))
      _ = volume (translate (symmDiff (En (φ n)) (translate (unitBall d) (y₀ + y (φ n)))) (-(y (φ n)))) :=
          (volume_translate _ _).symm
      _ = volume (symmDiff (F n) (translate (unitBall d) y₀)) := by
          rw [translate_symmDiff, translate_translate, add_neg_cancel_right]
      _ ≤ volume (symmDiff (F n) A) + volume (symmDiff A (translate (unitBall d) y₀)) :=
          (measure_mono (symmDiff_subset_union_symmDiff _ A _)).trans (measure_union_le _ _)
      _ = volume (symmDiff (F n) A) := by rw [hy₀, add_zero]
  · intro ε hε
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop,
        excess γ (dilate (R (φ n)) (En (φ n))) / R (φ n) ^ (d - 1) <
          surfaceConst γ d * (perimeter (unitBall d)).toReal - ε := by
      rw [Filter.not_eventually] at hnot
      simpa only [not_le] using hnot
    let S : Set ℕ := {n | excess γ (dilate (R (φ n)) (En (φ n))) / R (φ n) ^ (d - 1) <
      surfaceConst γ d * (perimeter (unitBall d)).toReal - ε}
    have hS_inf : S.Infinite := Set.infinite_of_forall_exists_gt fun N => by
      obtain ⟨n, hn, hmem⟩ := Filter.frequently_atTop.mp hfreq (N + 1)
      exact ⟨n, hmem, by omega⟩
    let ψ : ℕ → ℕ := Nat.nth (· ∈ S)
    have hψ_strict : StrictMono ψ := Nat.nth_strictMono hS_inf
    have hM_lt : ∀ m, excess γ (dilate (R (φ (ψ m))) (En (φ (ψ m)))) ≤
        (surfaceConst γ d * (perimeter (unitBall d)).toReal - ε) * R (φ (ψ m)) ^ (d - 1) := by
      intro m
      have hm : excess γ (dilate (R (φ (ψ m))) (En (φ (ψ m)))) / R (φ (ψ m)) ^ (d - 1) <
          surfaceConst γ d * (perimeter (unitBall d)).toReal - ε :=
        Nat.nth_mem_of_infinite hS_inf m
      exact ((div_lt_iff₀ (pow_pos (hRpos (φ (ψ m))) (d - 1))).mp hm).le
    have hp := profiles_core hd hγ hDG
      (hR.comp (hφ_strict.tendsto_atTop.comp hψ_strict.tendsto_atTop))
      (fun m => hRpos (φ (ψ m)))
      (fun m => hopen (φ (ψ m)))
      (fun m => hne_all (φ (ψ m)))
      (C₀ := 1)
      (fun m => by rw [hvol, ENNReal.ofReal_one])
      (M := surfaceConst γ d * (perimeter (unitBall d)).toReal - ε)
      hM_lt
      (K := 1)
      (fun _ m => y (φ (ψ m)))
      (fun k l hkl => absurd (Subsingleton.elim k l) hkl)
      (fun _ => A)
      (fun _ => hA_meas)
      (fun _ => hF_conv.comp hψ_strict.tendsto_atTop)
    have hle : surfaceConst γ d * (perimeter A).toReal ≤
        surfaceConst γ d * (perimeter (unitBall d)).toReal - ε := by
      simpa [Fin.sum_univ_one] using hp.2
    rw [hperA_eq] at hle
    linarith

/-- **Lemma 5.1** of the paper. -/
theorem compactness [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d)
    (hiso : IsoperimetricInequality d) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hRpos : ∀ n, 0 < R n)
    {En : ℕ → Set (E d)} (hopen : ∀ n, IsOpen (En n)) (hvol : ∀ n, volume (En n) = 1)
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, excess γ (dilate (R n) (En n))
      ≤ (surfaceConst γ d * (perimeter (unitBall d)).toReal + ε) * R n ^ (d - 1)) :
    Tendsto (fun n => ⨅ y : E d, volume (symmDiff (En n) (translate (unitBall d) y))) atTop (𝓝 0) ∧
    Tendsto (fun n => excess γ (dilate (R n) (En n)) / R n ^ (d - 1)) atTop
      (𝓝 (surfaceConst γ d * (perimeter (unitBall d)).toReal)) := by
  constructor
  · rw [tendsto_order]
    refine ⟨fun _ h => absurd h (not_lt_zero'), fun ε hε => ?_⟩
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop,
        ε ≤ ⨅ y : E d, volume (symmDiff (En n) (translate (unitBall d) y)) := by
      rw [Filter.not_eventually] at hnot
      simpa only [not_lt] using hnot
    let S : Set ℕ := {n | ε ≤ ⨅ y : E d, volume (symmDiff (En n) (translate (unitBall d) y))}
    have hS_inf : S.Infinite := Set.infinite_of_forall_exists_gt fun N => by
      obtain ⟨n, hn, hmem⟩ := Filter.frequently_atTop.mp hfreq (N + 1)
      exact ⟨n, hmem, by omega⟩
    let ns : ℕ → ℕ := Nat.nth (· ∈ S)
    have hns_strict : StrictMono ns := Nat.nth_strictMono hS_inf
    obtain ⟨φ, _, hconv, _⟩ := compactness_subseq hd hγ hDG hiso
      (hR.comp hns_strict.tendsto_atTop)
      (fun n => hRpos (ns n))
      (fun n => hopen (ns n))
      (fun n => hvol (ns n))
      (fun ε' hε' => hns_strict.tendsto_atTop.eventually (hlim ε' hε'))
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hconv.eventually (Iio_mem_nhds hε))
    have hge : ε ≤ ⨅ y : E d, volume (symmDiff (En (ns (φ m))) (translate (unitBall d) y)) :=
      Nat.nth_mem_of_infinite hS_inf (φ m)
    exact not_lt_of_ge hge (hm m le_rfl)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hupper : ∀ᶠ n in atTop,
        excess γ (dilate (R n) (En n)) / R n ^ (d - 1) ≤
          surfaceConst γ d * (perimeter (unitBall d)).toReal + ε / 2 := by
      filter_upwards [hlim (ε / 2) (half_pos hε)] with n hn
      exact (div_le_iff₀ (pow_pos (hRpos n) (d - 1))).mpr hn
    have hlower : ∀ᶠ n in atTop,
        surfaceConst γ d * (perimeter (unitBall d)).toReal - ε / 2 ≤
          excess γ (dilate (R n) (En n)) / R n ^ (d - 1) := by
      by_contra hnot
      have hfreq : ∃ᶠ n in atTop,
          excess γ (dilate (R n) (En n)) / R n ^ (d - 1) <
            surfaceConst γ d * (perimeter (unitBall d)).toReal - ε / 2 := by
        rw [Filter.not_eventually] at hnot
        simpa only [not_le] using hnot
      let S : Set ℕ := {n | excess γ (dilate (R n) (En n)) / R n ^ (d - 1) <
        surfaceConst γ d * (perimeter (unitBall d)).toReal - ε / 2}
      have hS_inf : S.Infinite := Set.infinite_of_forall_exists_gt fun N => by
        obtain ⟨n, hn, hmem⟩ := Filter.frequently_atTop.mp hfreq (N + 1)
        exact ⟨n, hmem, by omega⟩
      let ns : ℕ → ℕ := Nat.nth (· ∈ S)
      have hns_strict : StrictMono ns := Nat.nth_strictMono hS_inf
      obtain ⟨φ, _, _, hlow⟩ := compactness_subseq hd hγ hDG hiso
        (hR.comp hns_strict.tendsto_atTop)
        (fun n => hRpos (ns n))
        (fun n => hopen (ns n))
        (fun n => hvol (ns n))
        (fun ε' hε' => hns_strict.tendsto_atTop.eventually (hlim ε' hε'))
      obtain ⟨m, hm⟩ := eventually_atTop.mp (hlow (ε / 2) (half_pos hε))
      have hlt : excess γ (dilate (R (ns (φ m))) (En (ns (φ m)))) / R (ns (φ m)) ^ (d - 1) <
          surfaceConst γ d * (perimeter (unitBall d)).toReal - ε / 2 :=
        Nat.nth_mem_of_infinite hS_inf (φ m)
      exact not_lt_of_ge (hm m le_rfl) hlt
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hupper.and hlower)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have ⟨hu, hl⟩ := hN n hn
    exact ⟨by linarith, by linarith⟩

end OptimalBalls

end
