-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Slices
public import OptimalBalls.Main

/-! # Lemma 3.3 and the values of the surface constant -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

private lemma single_apply_same {m : ℕ} (i : Fin m) :
    (EuclideanSpace.single i (1 : ℝ)) i = 1 := by
  simp

private lemma single_apply_ne {m : ℕ} {i j : Fin m} (h : j ≠ i) :
    (EuclideanSpace.single i (1 : ℝ)) j = 0 := by
  simp [h]

private lemma norm_single_one {m : ℕ} (i : Fin m) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma inner_single_one {m : ℕ} (x : E m) (i : Fin m) :
    inner ℝ x (EuclideanSpace.single i 1) = x i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma consE_zero {n : ℕ} (t : ℝ) (x' : E n) : consE t x' 0 = t := by
  simp [consE]

private lemma consE_succ {n : ℕ} (t : ℝ) (x' : E n) (i : Fin n) : consE t x' i.succ = x' i := by
  simp [consE]

private lemma volume_box {m : ℕ} (lo up : Fin m → ℝ) :
    volume {x : E m | ∀ i, x i ∈ Ioo (lo i) (up i)} = ∏ i, ENNReal.ofReal (up i - lo i) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin m)
  have hms : MeasurableSet (Set.univ.pi fun i => Ioo (lo i) (up i)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hpre : {x : E m | ∀ i, x i ∈ Ioo (lo i) (up i)} =
      (@WithLp.ofLp 2 (Fin m → ℝ)) ⁻¹' (Set.univ.pi fun i => Ioo (lo i) (up i)) := by
    ext x
    simp
  rw [hpre, ← Measure.map_apply hmp.measurable hms, hmp.map_eq, volume_pi_pi]
  simp [Real.volume_Ioo]

private lemma volume_real_box {m : ℕ} (lo up : Fin m → ℝ) (h : ∀ i, lo i ≤ up i) :
    volume.real {x : E m | ∀ i, x i ∈ Ioo (lo i) (up i)} = ∏ i, (up i - lo i) := by
  change (volume _).toReal = _
  rw [volume_box, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (sub_nonneg.mpr (h i))

private lemma volume_real_le_box {m : ℕ} {A : Set (E m)} (lo up : Fin m → ℝ) (h : ∀ i, lo i ≤ up i)
    (hsub : A ⊆ {x : E m | ∀ i, x i ∈ Ioo (lo i) (up i)}) :
    volume.real A ≤ ∏ i, (up i - lo i) := by
  rw [← volume_real_box lo up h]
  change (volume A).toReal ≤ (volume _).toReal
  apply ENNReal.toReal_mono _ (measure_mono hsub)
  rw [volume_box]
  exact Finset.prod_induction _ (· ≠ ⊤) (fun _ _ ha hb => ENNReal.mul_ne_top ha hb)
    ENNReal.one_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

private abbrev boxIdx (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 1) ≃ Fin ((n + 1) + (n + 1)) :=
  finSumFinEquiv

private def boxNormal (n : ℕ) (k : Fin ((n + 1) + (n + 1))) : E (n + 1) :=
  match (boxIdx n).symm k with
  | Sum.inl i => EuclideanSpace.single i 1
  | Sum.inr i => -(EuclideanSpace.single i 1)

private def boxBound (n : ℕ) (h : ℝ) (k : Fin ((n + 1) + (n + 1))) : ℝ :=
  match (boxIdx n).symm k with
  | Sum.inl i => if i = 0 then h else 1
  | Sum.inr i => if i = 0 then h else 1

private lemma boxNormal_inl (n : ℕ) (i : Fin (n + 1)) :
    boxNormal n (boxIdx n (Sum.inl i)) = EuclideanSpace.single i 1 := by
  simp only [boxNormal, Equiv.symm_apply_apply]

private lemma boxNormal_inr (n : ℕ) (i : Fin (n + 1)) :
    boxNormal n (boxIdx n (Sum.inr i)) = -(EuclideanSpace.single i 1) := by
  simp only [boxNormal, Equiv.symm_apply_apply]

private lemma boxBound_inl (n : ℕ) (h : ℝ) (i : Fin (n + 1)) :
    boxBound n h (boxIdx n (Sum.inl i)) = if i = 0 then h else 1 := by
  simp only [boxBound, Equiv.symm_apply_apply]

private lemma boxBound_inr (n : ℕ) (h : ℝ) (i : Fin (n + 1)) :
    boxBound n h (boxIdx n (Sum.inr i)) = if i = 0 then h else 1 := by
  simp only [boxBound, Equiv.symm_apply_apply]

private lemma boxNormal_norm (n : ℕ) (k : Fin ((n + 1) + (n + 1))) : ‖boxNormal n k‖ = 1 := by
  unfold boxNormal
  cases (boxIdx n).symm k with
  | inl i => exact norm_single_one i
  | inr i => rw [norm_neg]; exact norm_single_one i

private lemma boxNormal_injective (n : ℕ) : Function.Injective (boxNormal n) := by
  intro k₁ k₂ h
  apply (boxIdx n).symm.injective
  unfold boxNormal at h
  rcases h1 : (boxIdx n).symm k₁ with i | i <;>
    rcases h2 : (boxIdx n).symm k₂ with j | j <;>
    rw [h1, h2] at h <;> dsimp only at h
  · congr 1
    by_contra hij
    have heval := congr_arg (fun w : E (n + 1) => w i) h
    rw [single_apply_same, single_apply_ne hij] at heval
    linarith
  · exfalso
    have heval := congr_arg (fun w : E (n + 1) => w i) h
    rw [PiLp.neg_apply, single_apply_same] at heval
    by_cases hij : i = j
    · subst hij
      rw [single_apply_same] at heval
      linarith
    · rw [single_apply_ne hij] at heval
      linarith
  · exfalso
    have heval := congr_arg (fun w : E (n + 1) => w i) h
    rw [PiLp.neg_apply, single_apply_same] at heval
    by_cases hij : i = j
    · subst hij
      rw [single_apply_same] at heval
      linarith
    · rw [single_apply_ne hij] at heval
      linarith
  · congr 1
    by_contra hij
    have heval := congr_arg (fun w : E (n + 1) => w i) h
    rw [PiLp.neg_apply, PiLp.neg_apply, single_apply_same, single_apply_ne hij] at heval
    linarith

private lemma boxBound_pos (n : ℕ) {h : ℝ} (hh : 0 < h) (k : Fin ((n + 1) + (n + 1))) :
    0 < boxBound n h k := by
  unfold boxBound
  cases (boxIdx n).symm k with
  | inl i => dsimp only; split_ifs <;> linarith
  | inr i => dsimp only; split_ifs <;> linarith

private lemma isBounded_poly_box (n : ℕ) {h : ℝ} (hh1 : h < 1) :
    Bornology.IsBounded (poly (boxNormal n) (boxBound n h)) := by
  refine (Metric.isBounded_closedBall :
    Bornology.IsBounded (Metric.closedBall (0 : E (n + 1)) (Real.sqrt (n + 1)))).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin (n + 1), ‖x i‖ ^ 2
      ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hx (boxIdx n (Sum.inl i))
        have h2 := hx (boxIdx n (Sum.inr i))
        rw [boxNormal_inl, boxBound_inl, inner_single_one] at h1
        rw [boxNormal_inr, boxBound_inr, inner_neg_right, inner_single_one] at h2
        have hb : (if i = 0 then h else 1) ≤ 1 := by split_ifs <;> linarith
        have habs : |x i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (x i)]
    _ = (n : ℝ) + 1 := by simp

private lemma faceLayer_box_inl_zero {n : ℕ} {h R : ℝ} (hR : 0 < R) :
    volume.real (faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inl 0))) ≤
      (2 * R) ^ n := by
  let lo : Fin (n + 1) → ℝ := fun i => if i = 0 then R * h - 1 else -R
  let up : Fin (n + 1) → ℝ := fun i => if i = 0 then R * h else R
  have hle : ∀ i, lo i ≤ up i := fun i => by simp only [lo, up]; split_ifs <;> linarith
  have hsub : faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inl 0)) ⊆
      {x : E (n + 1) | ∀ i, x i ∈ Ioo (lo i) (up i)} := by
    rintro x ⟨h1, h2, h3⟩ i
    by_cases hi : i = 0
    · subst hi
      rw [boxNormal_inl, boxBound_inl, inner_single_one] at h1 h2
      simp only [↓reduceIte] at h1 h2
      simp only [lo, up, ↓reduceIte, mem_Ioo]
      exact ⟨h1, h2⟩
    · have hne1 : boxIdx n (Sum.inl i) ≠ boxIdx n (Sum.inl 0) :=
        fun heq => hi (Sum.inl.inj ((boxIdx n).injective heq))
      have hne2 : boxIdx n (Sum.inr i) ≠ boxIdx n (Sum.inl 0) :=
        fun heq => by cases (boxIdx n).injective heq
      have hu := h3 _ hne1
      have hl := h3 _ hne2
      rw [boxNormal_inl, boxBound_inl, inner_single_one] at hu
      rw [boxNormal_inr, boxBound_inr, inner_neg_right, inner_single_one] at hl
      simp [hi] at hu hl
      simp [lo, up, hi]
      constructor <;> linarith
  calc volume.real (faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inl 0)))
      ≤ ∏ i : Fin (n + 1), (up i - lo i) := volume_real_le_box lo up hle hsub
    _ = (up 0 - lo 0) * ∏ j : Fin n, (up j.succ - lo j.succ) := Fin.prod_univ_succ _
    _ = 1 * ∏ _j : Fin n, (2 * R) := by
        congr 1
        · simp only [lo, up, ↓reduceIte]; ring
        · refine Finset.prod_congr rfl fun j _ => ?_
          simp only [lo, up, Fin.succ_ne_zero, ↓reduceIte]; ring
    _ = (2 * R) ^ n := by simp

private lemma faceLayer_box_inr_zero {n : ℕ} {h R : ℝ} (hR : 0 < R) :
    volume.real (faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inr 0))) ≤
      (2 * R) ^ n := by
  let lo : Fin (n + 1) → ℝ := fun i => if i = 0 then -(R * h) else -R
  let up : Fin (n + 1) → ℝ := fun i => if i = 0 then -(R * h - 1) else R
  have hle : ∀ i, lo i ≤ up i := fun i => by simp only [lo, up]; split_ifs <;> linarith
  have hsub : faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inr 0)) ⊆
      {x : E (n + 1) | ∀ i, x i ∈ Ioo (lo i) (up i)} := by
    rintro x ⟨h1, h2, h3⟩ i
    by_cases hi : i = 0
    · subst hi
      rw [boxNormal_inr, boxBound_inr, inner_neg_right, inner_single_one] at h1 h2
      simp only [↓reduceIte] at h1 h2
      simp only [lo, up, ↓reduceIte, mem_Ioo]
      constructor <;> linarith
    · have hne1 : boxIdx n (Sum.inl i) ≠ boxIdx n (Sum.inr 0) :=
        fun heq => by cases (boxIdx n).injective heq
      have hne2 : boxIdx n (Sum.inr i) ≠ boxIdx n (Sum.inr 0) :=
        fun heq => hi (Sum.inr.inj ((boxIdx n).injective heq))
      have hu := h3 _ hne1
      have hl := h3 _ hne2
      rw [boxNormal_inl, boxBound_inl, inner_single_one] at hu
      rw [boxNormal_inr, boxBound_inr, inner_neg_right, inner_single_one] at hl
      simp [hi] at hu hl
      simp [lo, up, hi]
      constructor <;> linarith
  calc volume.real (faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inr 0)))
      ≤ ∏ i : Fin (n + 1), (up i - lo i) := volume_real_le_box lo up hle hsub
    _ = (up 0 - lo 0) * ∏ j : Fin n, (up j.succ - lo j.succ) := Fin.prod_univ_succ _
    _ = 1 * ∏ _j : Fin n, (2 * R) := by
        congr 1
        · simp only [lo, up, ↓reduceIte]; ring
        · refine Finset.prod_congr rfl fun j _ => ?_
          simp only [lo, up, Fin.succ_ne_zero, ↓reduceIte]; ring
    _ = (2 * R) ^ n := by simp

private lemma faceLayer_box_inl_succ {n : ℕ} (hn : 1 ≤ n) {h R : ℝ} (hh0 : 0 < h) (hR : 0 < R)
    (j : Fin n) :
    volume.real (faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inl j.succ))) ≤
      h * (2 * R) ^ n := by
  let lo : Fin (n + 1) → ℝ := fun i => if i = j.succ then R - 1 else if i = 0 then -(R * h) else -R
  let up : Fin (n + 1) → ℝ := fun i => if i = j.succ then R else if i = 0 then R * h else R
  have hle : ∀ i, lo i ≤ up i := fun i => by simp only [lo, up]; split_ifs <;> nlinarith
  have hsub : faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inl j.succ)) ⊆
      {x : E (n + 1) | ∀ i, x i ∈ Ioo (lo i) (up i)} := by
    rintro x ⟨h1, h2, h3⟩ i
    by_cases hij : i = j.succ
    · subst hij
      rw [boxNormal_inl, boxBound_inl, inner_single_one] at h1 h2
      simp [Fin.succ_ne_zero] at h1 h2
      simp [lo, up]
      exact ⟨h1, h2⟩
    · have hne1 : boxIdx n (Sum.inl i) ≠ boxIdx n (Sum.inl j.succ) :=
        fun heq => hij (Sum.inl.inj ((boxIdx n).injective heq))
      have hne2 : boxIdx n (Sum.inr i) ≠ boxIdx n (Sum.inl j.succ) :=
        fun heq => by cases (boxIdx n).injective heq
      have hu := h3 _ hne1
      have hl := h3 _ hne2
      rw [boxNormal_inl, boxBound_inl, inner_single_one] at hu
      rw [boxNormal_inr, boxBound_inr, inner_neg_right, inner_single_one] at hl
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte] at hu hl
        simp [lo, up, hij]
        constructor <;> linarith
      · simp [hi0] at hu hl
        simp [lo, up, hij, hi0]
        constructor <;> linarith
  have hprod : ∏ i : Fin (n + 1), (up i - lo i) = h * (2 * R) ^ n := by
    rw [Fin.prod_univ_succ]
    have h0 : up 0 - lo 0 = 2 * R * h := by
      simp only [lo, up, (Fin.succ_ne_zero j).symm, ↓reduceIte]; ring
    have hrest : ∏ l : Fin n, (up l.succ - lo l.succ) = (2 * R) ^ (n - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj : up j.succ - lo j.succ = 1 := by simp only [lo, up, ↓reduceIte]; ring
      have herase : ∏ l ∈ Finset.univ.erase j, (up l.succ - lo l.succ) =
          ∏ _l ∈ Finset.univ.erase j, (2 * R) := by
        refine Finset.prod_congr rfl fun l hl => ?_
        have hlj : l.succ ≠ j.succ := fun heq => Finset.ne_of_mem_erase hl (Fin.succ_injective _ heq)
        simp only [lo, up, hlj, Fin.succ_ne_zero, ↓reduceIte]; ring
      rw [hj, one_mul, herase, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest]
    have hpow : (2 * R) ^ n = (2 * R) * (2 * R) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [hpow]
    ring
  calc volume.real (faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inl j.succ)))
      ≤ ∏ i : Fin (n + 1), (up i - lo i) := volume_real_le_box lo up hle hsub
    _ = h * (2 * R) ^ n := hprod

private lemma faceLayer_box_inr_succ {n : ℕ} (hn : 1 ≤ n) {h R : ℝ} (hh0 : 0 < h) (hR : 0 < R)
    (j : Fin n) :
    volume.real (faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inr j.succ))) ≤
      h * (2 * R) ^ n := by
  let lo : Fin (n + 1) → ℝ := fun i => if i = j.succ then -R else if i = 0 then -(R * h) else -R
  let up : Fin (n + 1) → ℝ := fun i => if i = j.succ then -(R - 1) else if i = 0 then R * h else R
  have hle : ∀ i, lo i ≤ up i := fun i => by simp only [lo, up]; split_ifs <;> nlinarith
  have hsub : faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inr j.succ)) ⊆
      {x : E (n + 1) | ∀ i, x i ∈ Ioo (lo i) (up i)} := by
    rintro x ⟨h1, h2, h3⟩ i
    by_cases hij : i = j.succ
    · subst hij
      rw [boxNormal_inr, boxBound_inr, inner_neg_right, inner_single_one] at h1 h2
      simp [Fin.succ_ne_zero] at h1 h2
      simp [lo, up]
      constructor <;> linarith
    · have hne1 : boxIdx n (Sum.inl i) ≠ boxIdx n (Sum.inr j.succ) :=
        fun heq => by cases (boxIdx n).injective heq
      have hne2 : boxIdx n (Sum.inr i) ≠ boxIdx n (Sum.inr j.succ) :=
        fun heq => hij (Sum.inr.inj ((boxIdx n).injective heq))
      have hu := h3 _ hne1
      have hl := h3 _ hne2
      rw [boxNormal_inl, boxBound_inl, inner_single_one] at hu
      rw [boxNormal_inr, boxBound_inr, inner_neg_right, inner_single_one] at hl
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte] at hu hl
        simp [lo, up, hij]
        constructor <;> linarith
      · simp [hi0] at hu hl
        simp [lo, up, hij, hi0]
        constructor <;> linarith
  have hprod : ∏ i : Fin (n + 1), (up i - lo i) = h * (2 * R) ^ n := by
    rw [Fin.prod_univ_succ]
    have h0 : up 0 - lo 0 = 2 * R * h := by
      simp only [lo, up, (Fin.succ_ne_zero j).symm, ↓reduceIte]; ring
    have hrest : ∏ l : Fin n, (up l.succ - lo l.succ) = (2 * R) ^ (n - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj : up j.succ - lo j.succ = 1 := by simp only [lo, up, ↓reduceIte]; ring
      have herase : ∏ l ∈ Finset.univ.erase j, (up l.succ - lo l.succ) =
          ∏ _l ∈ Finset.univ.erase j, (2 * R) := by
        refine Finset.prod_congr rfl fun l hl => ?_
        have hlj : l.succ ≠ j.succ := fun heq => Finset.ne_of_mem_erase hl (Fin.succ_injective _ heq)
        simp only [lo, up, hlj, Fin.succ_ne_zero, ↓reduceIte]; ring
      rw [hj, one_mul, herase, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest]
    have hpow : (2 * R) ^ n = (2 * R) * (2 * R) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [hpow]
    ring
  calc volume.real (faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inr j.succ)))
      ≤ ∏ i : Fin (n + 1), (up i - lo i) := volume_real_le_box lo up hle hsub
    _ = h * (2 * R) ^ n := hprod

private lemma sum_faceLayer_box_le {n : ℕ} (hn : 1 ≤ n) {h R : ℝ} (hh0 : 0 < h) (hR : 0 < R) :
    ∑ k, volume.real (faceLayer (boxNormal n) (boxBound n h) R k) ≤
      2 * (1 + (n : ℝ) * h) * (2 * R) ^ n := by
  rw [← Equiv.sum_comp (boxIdx n), Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 := faceLayer_box_inl_zero (n := n) (h := h) hR
  have h2 : ∑ j : Fin n,
      volume.real (faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inl j.succ))) ≤
      (n : ℝ) * (h * (2 * R) ^ n) := by
    calc _ ≤ ∑ _j : Fin n, (h * (2 * R) ^ n) :=
            Finset.sum_le_sum fun j _ => faceLayer_box_inl_succ hn hh0 hR j
      _ = (n : ℝ) * (h * (2 * R) ^ n) := by simp
  have h3 := faceLayer_box_inr_zero (n := n) (h := h) hR
  have h4 : ∑ j : Fin n,
      volume.real (faceLayer (boxNormal n) (boxBound n h) R (boxIdx n (Sum.inr j.succ))) ≤
      (n : ℝ) * (h * (2 * R) ^ n) := by
    calc _ ≤ ∑ _j : Fin n, (h * (2 * R) ^ n) :=
            Finset.sum_le_sum fun j _ => faceLayer_box_inr_succ hn hh0 hR j
      _ = (n : ℝ) * (h * (2 * R) ^ n) := by simp
  calc _ ≤ (2 * R) ^ n + (n : ℝ) * (h * (2 * R) ^ n) +
          ((2 * R) ^ n + (n : ℝ) * (h * (2 * R) ^ n)) := by linarith
    _ = 2 * (1 + (n : ℝ) * h) * (2 * R) ^ n := by ring

private lemma cell_bound_of_h_eps {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 3 / 2 ≤ γ)
    (hLW : LaptevWeidl γ n) (c : Cell (n + 1)) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {ε : ℝ} (hε0 : 0 < ε) :
    weylConst γ n * (1 / 2 - ε) ≤
      2 * (1 + (n : ℝ) * h) * (c.cellEnergy γ / (2 * c.S) ^ n) := by
  haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure (by linarith)
  obtain ⟨C, R₀, hC, hR₀, hrec⟩ := recovery (d := n + 1) (by omega) c
    (boxNormal_norm n) (boxNormal_injective n) (boxBound_pos n hh0) (isBounded_poly_box n hh1)
  have hS_pos : 0 < (2 * c.S) ^ n := pow_pos (by linarith [c.one_le]) n
  have hcE_nonneg : 0 ≤ c.cellEnergy γ := by
    obtain ⟨s₀, hs₀, hlow⟩ := cell_energy_lower (d := n + 1) (γ := γ) (by omega) (by linarith)
    have h1 := hlow c
    simp only [Nat.add_sub_cancel] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hS_pos.le
    rw [div_mul_cancel₀ _ hS_pos.ne'] at h2
    linarith [mul_pos hs₀ hS_pos]
  have hβ : 1 < γ + (n : ℝ) / 2 := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hdef : ∀ᶠ l in atTop, 1 / 2 - ε ≤ intervalDeficit (γ + (n : ℝ) / 2) l :=
    (intervalDeficit_tendsto hβ).eventually (Ici_mem_nhds (by linarith))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hdef
  let R₁ : ℝ := max (max R₀ (C + 2)) ((max L₀ 0 + 2 * C + 3) / (2 * h) + 1)
  have hbound : ∀ R : ℝ, R₁ ≤ R →
      weylConst γ n * (1 - (C + 1) / R) ^ n * (1 / 2 - ε) ≤
        2 * (1 + (n : ℝ) * h) * (c.cellEnergy γ / (2 * c.S) ^ n) + (γ * C / 2 ^ n) * R⁻¹ := by
    intro R hR
    have hRR₀ : R₀ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
    have hRC : C + 2 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
    have hRL : (max L₀ 0 + 2 * C + 3) / (2 * h) + 1 ≤ R := le_trans (le_max_right _ _) hR
    have hRpos : 0 < R := by linarith
    have h2Rh : max L₀ 0 + 2 * C + 3 + 2 * h ≤ 2 * R * h := by
      have h1 := mul_le_mul_of_nonneg_right hRL (by linarith : (0 : ℝ) ≤ 2 * h)
      have h2h : 2 * h ≠ 0 := by linarith
      have hsimp : ((max L₀ 0 + 2 * C + 3) / (2 * h) + 1) * (2 * h) =
          max L₀ 0 + 2 * C + 3 + 2 * h := by
        rw [add_mul, div_mul_cancel₀ _ h2h, one_mul]
      have hRh : R * (2 * h) = 2 * R * h := by ring
      linarith
    obtain ⟨Ω, N, hΩ, hne, hbddΩ, _, hmemΩ, hN, hach, _⟩ := hrec R hRR₀
    simp only [Nat.add_sub_cancel] at hN
    have hvolΩ : volume Ω ≠ ⊤ := hbddΩ.measure_lt_top.ne
    let e : ℝ → ℝ := fun θ => ((∑ k, N k : ℕ) : ℝ) * (c.sea θ + c.states θ) + C * R ^ (n - 1)
    have he_int : Integrable e (rieszMeasure γ) :=
      ((c.integrable (by linarith)).const_mul _).add (integrable_const _)
    have hex_le : excess γ Ω ≤ ∫ θ, e θ ∂(rieszMeasure γ) := by
      refine excess_le_of_achieves (d := n + 1) (by omega) (by linarith) hΩ hne hvolΩ he_int ?_
      intro θ hθ
      obtain ⟨T, K, hTK, hboundθ, _⟩ := hach θ hθ
      rw [show n + 1 - 2 = n - 1 by omega] at hboundθ
      exact ⟨T, K, hTK, hboundθ⟩
    have hint_e : ∫ θ, e θ ∂(rieszMeasure γ) =
        ((∑ k, N k : ℕ) : ℝ) * c.cellEnergy γ + γ * (C * R ^ (n - 1)) := by
      have hconst : ∫ _θ, (C * R ^ (n - 1)) ∂(rieszMeasure γ) = γ * (C * R ^ (n - 1)) := by
        rw [integral_const, smul_eq_mul]
        have hmu : (rieszMeasure γ).real univ = γ := by
          change (rieszMeasure γ univ).toReal = γ
          rw [rieszMeasure_univ (by linarith), ENNReal.toReal_ofReal (by linarith)]
        exact congrArg (· * (C * R ^ (n - 1))) hmu
      change ∫ θ, (((∑ k, N k : ℕ) : ℝ) * (c.sea θ + c.states θ) + C * R ^ (n - 1)) ∂(rieszMeasure γ) = _
      rw [integral_add ((c.integrable (by linarith)).const_mul _) (integrable_const _),
        integral_const_mul, hconst]
      rfl
    have hsumN : ((∑ k, N k : ℕ) : ℝ) * (2 * c.S) ^ n ≤ 2 * (1 + (n : ℝ) * h) * (2 * R) ^ n := by
      calc ((∑ k, N k : ℕ) : ℝ) * (2 * c.S) ^ n
          = ∑ k, (N k : ℝ) * (2 * c.S) ^ n := by rw [Nat.cast_sum, Finset.sum_mul]
        _ ≤ ∑ k, volume.real (faceLayer (boxNormal n) (boxBound n h) R k) :=
            Finset.sum_le_sum fun k _ => hN k
        _ ≤ 2 * (1 + (n : ℝ) * h) * (2 * R) ^ n := sum_faceLayer_box_le hn hh0 hRpos
    have hNcE : ((∑ k, N k : ℕ) : ℝ) * c.cellEnergy γ ≤
        2 * (1 + (n : ℝ) * h) * (2 * R) ^ n * (c.cellEnergy γ / (2 * c.S) ^ n) := by
      have hN_le : ((∑ k, N k : ℕ) : ℝ) ≤ 2 * (1 + (n : ℝ) * h) * (2 * R) ^ n / (2 * c.S) ^ n :=
        (le_div_iff₀ hS_pos).mpr hsumN
      calc ((∑ k, N k : ℕ) : ℝ) * c.cellEnergy γ
          ≤ (2 * (1 + (n : ℝ) * h) * (2 * R) ^ n / (2 * c.S) ^ n) * c.cellEnergy γ :=
            mul_le_mul_of_nonneg_right hN_le hcE_nonneg
        _ = 2 * (1 + (n : ℝ) * h) * (2 * R) ^ n * (c.cellEnergy γ / (2 * c.S) ^ n) := by ring
    let T : Set (E n) := {x' : E n | ∀ i : Fin n, x' i ∈ Ioo (-(R - C - 1)) (R - C - 1)}
    have hT_open : IsOpen T := by
      have hTeq : T = ⋂ i : Fin n, (fun x' : E n => x' i) ⁻¹' Ioo (-(R - C - 1)) (R - C - 1) := by
        ext x'
        simp [T]
      rw [hTeq]
      refine isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage ?_
      have hfun : (fun x' : E n => x' i) = fun x' => inner ℝ x' (EuclideanSpace.single i 1) :=
        funext fun x' => (inner_single_one x' i).symm
      rw [hfun]
      exact continuous_id.inner continuous_const
    have hvolT : volume.real T = (2 * (R - C - 1)) ^ n := by
      rw [volume_real_box (fun _ => -(R - C - 1)) (fun _ => R - C - 1) (fun _ => by linarith)]
      have h1 : ∏ _i : Fin n, ((R - C - 1) - -(R - C - 1)) = ∏ _i : Fin n, (2 * (R - C - 1)) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    let α : ℝ := -(R * h - C - 1)
    let α' : ℝ := R * h - C - 1
    have hα : α < α' := by
      have hL0 : 0 ≤ max L₀ 0 := le_max_right _ _
      simp only [α, α']
      linarith
    have hsec : ∀ x' ∈ T, ∀ t ∈ Icc α α', consE t x' ∈ Ω := by
      intro x' hx' t ht
      apply hmemΩ
      intro k
      rcases hk : (boxIdx n).symm k with i | i
      · have hkeq : k = boxIdx n (Sum.inl i) := by rw [← hk, Equiv.apply_symm_apply]
        rw [hkeq, boxNormal_inl, boxBound_inl, inner_single_one]
        refine Fin.cases ?_ ?_ i
        · simp only [↓reduceIte, consE_zero]
          linarith [ht.2]
        · intro j
          simp only [Fin.succ_ne_zero, ↓reduceIte, consE_succ]
          linarith [(hx' j).2]
      · have hkeq : k = boxIdx n (Sum.inr i) := by rw [← hk, Equiv.apply_symm_apply]
        rw [hkeq, boxNormal_inr, boxBound_inr, inner_neg_right, inner_single_one]
        refine Fin.cases ?_ ?_ i
        · simp only [↓reduceIte, consE_zero]
          linarith [ht.1]
        · intro j
          simp only [Fin.succ_ne_zero, ↓reduceIte, consE_succ]
          linarith [(hx' j).1]
    have hm : ∀ l : ℝ, α' - α - 1 ≤ l → 0 < l → 1 / 2 - ε ≤ intervalDeficit (γ + (n : ℝ) / 2) l := by
      intro l hl _
      apply hL₀
      have hL0 : L₀ ≤ max L₀ 0 := le_max_left _ _
      simp only [α, α'] at hl
      linarith
    have hex_ge : weylConst γ n * (2 * (R - C - 1)) ^ n * (1 / 2 - ε) ≤ excess γ Ω := by
      rw [← hvolT]
      exact excess_ge_slices hn hγ hLW hΩ hbddΩ hT_open hα hsec hm
    have hchain : weylConst γ n * (2 * (R - C - 1)) ^ n * (1 / 2 - ε) ≤
        2 * (1 + (n : ℝ) * h) * (2 * R) ^ n * (c.cellEnergy γ / (2 * c.S) ^ n) +
          γ * (C * R ^ (n - 1)) := by
      linarith [hex_ge, hex_le, hint_e, hNcE]
    have h2R_pos : 0 < (2 * R) ^ n := pow_pos (by linarith) n
    have hdiv := div_le_div_of_nonneg_right hchain h2R_pos.le
    have hlhs : weylConst γ n * (2 * (R - C - 1)) ^ n * (1 / 2 - ε) / (2 * R) ^ n =
        weylConst γ n * (1 - (C + 1) / R) ^ n * (1 / 2 - ε) := by
      have h1 : (2 * (R - C - 1)) / (2 * R) = 1 - (C + 1) / R := by
        rw [mul_div_mul_left _ _ two_ne_zero, sub_div, sub_div, div_self hRpos.ne']
        ring
      rw [← h1, div_pow]
      ring
    have hrhs : (2 * (1 + (n : ℝ) * h) * (2 * R) ^ n * (c.cellEnergy γ / (2 * c.S) ^ n) +
          γ * (C * R ^ (n - 1))) / (2 * R) ^ n =
        2 * (1 + (n : ℝ) * h) * (c.cellEnergy γ / (2 * c.S) ^ n) + (γ * C / 2 ^ n) * R⁻¹ := by
      rw [add_div]
      congr 1
      · calc 2 * (1 + (n : ℝ) * h) * (2 * R) ^ n * (c.cellEnergy γ / (2 * c.S) ^ n) / (2 * R) ^ n
            = 2 * (1 + (n : ℝ) * h) * (c.cellEnergy γ / (2 * c.S) ^ n) *
                ((2 * R) ^ n / (2 * R) ^ n) := by ring
          _ = 2 * (1 + (n : ℝ) * h) * (c.cellEnergy γ / (2 * c.S) ^ n) := by
              rw [div_self h2R_pos.ne', mul_one]
      · have hpow : (2 * R) ^ n = 2 ^ n * R ^ (n - 1) * R := by
          rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
        have hRn1 : R ^ (n - 1) ≠ 0 := (pow_pos hRpos _).ne'
        rw [hpow]
        calc γ * (C * R ^ (n - 1)) / (2 ^ n * R ^ (n - 1) * R)
            = (γ * C / 2 ^ n) * R⁻¹ * (R ^ (n - 1) / R ^ (n - 1)) := by ring
          _ = (γ * C / 2 ^ n) * R⁻¹ := by rw [div_self hRn1, mul_one]
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  have hlimL : Tendsto (fun R : ℝ => weylConst γ n * (1 - (C + 1) / R) ^ n * (1 / 2 - ε))
      atTop (𝓝 (weylConst γ n * (1 / 2 - ε))) := by
    have h1 : Tendsto (fun R : ℝ => (C + 1) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun R : ℝ => weylConst γ n * (1 - (C + 1) / R) ^ n * (1 / 2 - ε))
        atTop (𝓝 (weylConst γ n * (1 - 0) ^ n * (1 / 2 - ε))) :=
      (tendsto_const_nhds.mul ((tendsto_const_nhds.sub h1).pow n)).mul tendsto_const_nhds
    simpa using h2
  have hlimR : Tendsto (fun R : ℝ => 2 * (1 + (n : ℝ) * h) * (c.cellEnergy γ / (2 * c.S) ^ n) +
        (γ * C / 2 ^ n) * R⁻¹)
      atTop (𝓝 (2 * (1 + (n : ℝ) * h) * (c.cellEnergy γ / (2 * c.S) ^ n))) := by
    have h1 : Tendsto (fun R : ℝ => 2 * (1 + (n : ℝ) * h) * (c.cellEnergy γ / (2 * c.S) ^ n) +
          (γ * C / 2 ^ n) * R⁻¹)
        atTop (𝓝 (2 * (1 + (n : ℝ) * h) * (c.cellEnergy γ / (2 * c.S) ^ n) + (γ * C / 2 ^ n) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    simpa using h1
  exact le_of_tendsto_of_tendsto hlimL hlimR (Filter.eventually_atTop.mpr ⟨R₁, hbound⟩)

/-- **Lemma 3.3** of the paper: `s_{γ,d} ≥ L_{γ,d-1}/4` for `γ ≥ 3/2`. -/
theorem surfaceConst_ge [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 3 / 2 ≤ γ) (hLW : LaptevWeidl γ (d - 1)) :
    1 / 4 * weylConst γ (d - 1) ≤ surfaceConst γ d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  simp only [Nat.add_sub_cancel] at hLW ⊢
  apply le_csInf
  · obtain ⟨c₀, _⟩ := exists_flat_cell (d := n + 1)
    exact ⟨_, c₀, rfl⟩
  · rintro _ ⟨c, rfl⟩
    simp only [Nat.add_sub_cancel]
    set L := weylConst γ n
    set A := c.cellEnergy γ / (2 * c.S) ^ n
    have hL_nonneg : 0 ≤ L := weylConst_nonneg γ
    have hA_nonneg : 0 ≤ A := by
      obtain ⟨s₀, hs₀, hlow⟩ := cell_energy_lower (d := n + 1) (γ := γ) (by omega) (by linarith)
      have h1 := hlow c
      simp only [Nat.add_sub_cancel] at h1
      linarith
    have h_no_eps : ∀ h : ℝ, 0 < h → h < 1 → L * (1 / 2) ≤ 2 * (1 + (n : ℝ) * h) * A := by
      intro h hh0 hh1
      by_contra hlt
      push Not at hlt
      set δ := L * (1 / 2) - 2 * (1 + (n : ℝ) * h) * A with hδ_def
      have hδ : 0 < δ := sub_pos.mpr hlt
      set ε := δ / (2 * (L + 1)) with hε_def
      have hε0 : 0 < ε := div_pos hδ (by linarith)
      have hle := cell_bound_of_h_eps hn hγ hLW c hh0 hh1 hε0
      change L * (1 / 2 - ε) ≤ 2 * (1 + (n : ℝ) * h) * A at hle
      have hexp : L * (1 / 2 - ε) = L * (1 / 2) - L * ε := by ring
      have hLε : L * ε ≤ δ / 2 := by
        have h2L1 : 0 < 2 * (L + 1) := by linarith
        have hε_eq : (L + 1) * (δ / (2 * (L + 1))) = δ / 2 := by
          rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
          calc (L + 1) * (δ / (2 * (L + 1))) * 2
              = δ / (2 * (L + 1)) * (2 * (L + 1)) := by ring
            _ = δ := div_mul_cancel₀ _ h2L1.ne'
        calc L * ε ≤ (L + 1) * (δ / (2 * (L + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) hε0.le
          _ = δ / 2 := hε_eq
      linarith
    have h_no_h : L * (1 / 2) ≤ 2 * A := by
      by_contra hlt
      push Not at hlt
      set δ := L * (1 / 2) - 2 * A with hδ_def
      have hδ : 0 < δ := sub_pos.mpr hlt
      set M := 2 * (n : ℝ) * A + 1 with hM_def
      have hM : 0 < M := by positivity
      set h := min (1 / 2) (δ / (2 * M))
      have hh0 : 0 < h := lt_min (by norm_num) (div_pos hδ (by linarith))
      have hh1 : h < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hh2 : h ≤ δ / (2 * M) := min_le_right _ _
      have hle := h_no_eps h hh0 hh1
      have hexp : 2 * (1 + (n : ℝ) * h) * A = 2 * A + 2 * (n : ℝ) * h * A := by ring
      have hMh : 2 * (n : ℝ) * h * A ≤ δ / 2 := by
        have h2M : 0 < 2 * M := by linarith
        have hMeq : M * (δ / (2 * M)) = δ / 2 := by
          rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
          calc M * (δ / (2 * M)) * 2
              = δ / (2 * M) * (2 * M) := by ring
            _ = δ := div_mul_cancel₀ _ h2M.ne'
        calc 2 * (n : ℝ) * h * A = (2 * (n : ℝ) * A) * h := by ring
          _ ≤ M * (δ / (2 * M)) := mul_le_mul (by linarith) hh2 hh0.le hM.le
          _ = δ / 2 := hMeq
      linarith
    linarith

/-- `s_{γ,d} ≤ L_{γ,d-1}/4`, from the asymptotics of Frank and Larson for the ball. -/
theorem surfaceConst_le_quarter [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d)
    (hFL : FrankLarsonBall γ d) : surfaceConst γ d ≤ 1 / 4 * weylConst γ (d - 1) := by
  have hzero : Tendsto (fun lam : ℝ => lam ^ (-γ - ((d : ℝ) - 1) / 2) *
      (rieszMean γ (unitBall d) lam - weylConst γ d * lam ^ (γ + (d : ℝ) / 2) +
        1 / 4 * weylConst γ (d - 1) * lam ^ (γ + ((d : ℝ) - 1) / 2) * ((d : ℝ) / unitRadius d)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := Asymptotics.isLittleO_iff.mp hFL (half_pos hε)
    filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with lam hlam hpos
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _)] at hlam
    have hpow : lam ^ (-γ - ((d : ℝ) - 1) / 2) * lam ^ (γ + ((d : ℝ) - 1) / 2) = 1 := by
      rw [← Real.rpow_add hpos]
      have : -γ - ((d : ℝ) - 1) / 2 + (γ + ((d : ℝ) - 1) / 2) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hle : lam ^ (-γ - ((d : ℝ) - 1) / 2) *
        |rieszMean γ (unitBall d) lam - weylConst γ d * lam ^ (γ + (d : ℝ) / 2) +
          1 / 4 * weylConst γ (d - 1) * lam ^ (γ + ((d : ℝ) - 1) / 2) * ((d : ℝ) / unitRadius d)|
        ≤ ε / 2 := by
      calc _ ≤ lam ^ (-γ - ((d : ℝ) - 1) / 2) * (ε / 2 * lam ^ (γ + ((d : ℝ) - 1) / 2)) :=
              mul_le_mul_of_nonneg_left hlam (Real.rpow_nonneg hpos.le _)
        _ = ε / 2 * (lam ^ (-γ - ((d : ℝ) - 1) / 2) * lam ^ (γ + ((d : ℝ) - 1) / 2)) := by ring
        _ = ε / 2 := by rw [hpow, mul_one]
    linarith
  have hlim : Tendsto (fun lam : ℝ => lam ^ (-γ - ((d : ℝ) - 1) / 2) *
      (rieszMean γ (unitBall d) lam - weylConst γ d * lam ^ (γ + (d : ℝ) / 2) *
        volume.real (unitBall d)))
      atTop (𝓝 (-(1 / 4 * weylConst γ (d - 1) * ((d : ℝ) / unitRadius d)))) := by
    have h1 := hzero.sub_const (1 / 4 * weylConst γ (d - 1) * ((d : ℝ) / unitRadius d))
    rw [zero_sub] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hpos
    have hvol1 : volume.real (unitBall d) = 1 := by
      change (volume (unitBall d)).toReal = 1
      rw [volume_unitBall (by omega), ENNReal.toReal_one]
    have hpow : lam ^ (-γ - ((d : ℝ) - 1) / 2) * lam ^ (γ + ((d : ℝ) - 1) / 2) = 1 := by
      rw [← Real.rpow_add hpos]
      have : -γ - ((d : ℝ) - 1) / 2 + (γ + ((d : ℝ) - 1) / 2) = 0 := by ring
      rw [this, Real.rpow_zero]
    rw [hvol1, mul_one]
    calc lam ^ (-γ - ((d : ℝ) - 1) / 2) *
          (rieszMean γ (unitBall d) lam - weylConst γ d * lam ^ (γ + (d : ℝ) / 2) +
            1 / 4 * weylConst γ (d - 1) * lam ^ (γ + ((d : ℝ) - 1) / 2) * ((d : ℝ) / unitRadius d)) -
          1 / 4 * weylConst γ (d - 1) * ((d : ℝ) / unitRadius d)
        = lam ^ (-γ - ((d : ℝ) - 1) / 2) *
            (rieszMean γ (unitBall d) lam - weylConst γ d * lam ^ (γ + (d : ℝ) / 2)) +
          1 / 4 * weylConst γ (d - 1) * ((d : ℝ) / unitRadius d) *
            (lam ^ (-γ - ((d : ℝ) - 1) / 2) * lam ^ (γ + ((d : ℝ) - 1) / 2) - 1) := by ring
      _ = lam ^ (-γ - ((d : ℝ) - 1) / 2) *
            (rieszMean γ (unitBall d) lam - weylConst γ d * lam ^ (γ + (d : ℝ) / 2)) := by
          rw [hpow]; ring
  have ht_nat : Tendsto (fun n : ℕ => ((((n : ℝ) ^ (-γ - ((d : ℝ) - 1) / 2) *
      (rieszMean γ (unitBall d) (n : ℝ) - weylConst γ d * (n : ℝ) ^ (γ + (d : ℝ) / 2) *
        volume.real (unitBall d)) : ℝ) : EReal)))
      atTop (𝓝 ((-(1 / 4 * weylConst γ (d - 1) * ((d : ℝ) / unitRadius d)) : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (hlim.comp tendsto_natCast_atTop_atTop)
  have hls := lower_semicontinuity hd hγ hDG (lam := fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop
    (Ω := fun _ => unitBall d) (fun _ => Metric.isOpen_ball)
    (fun _ => ⟨0, Metric.mem_ball_self (unitRadius_pos (by omega))⟩)
    (C₀ := 1) (fun _ => by rw [volume_unitBall (by omega), ENNReal.ofReal_one])
    (A := unitBall d) Metric.isOpen_ball.measurableSet (fun r => by simp [symmDiff_self])
  rw [ht_nat.limsup_eq] at hls
  have hP_ne : perimeter (unitBall d) ≠ ⊤ := (perimeter_unitBall_lt_top (by omega)).ne
  have hP_eq : (perimeter (unitBall d) : EReal) = ((perimeter (unitBall d)).toReal : EReal) := by
    rw [← ENNReal.coe_toNNReal hP_ne]
    first | rfl | simp | norm_cast
  rw [hP_eq, ← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hls
  have hPB_ge : (d : ℝ) / unitRadius d ≤ (perimeter (unitBall d)).toReal :=
    perimeter_unitBall_ge (by omega)
  have hd_pos : 0 < (d : ℝ) / unitRadius d :=
    div_pos (Nat.cast_pos.mpr (by omega)) (unitRadius_pos (by omega))
  have hPB_pos : 0 < (perimeter (unitBall d)).toReal := lt_of_lt_of_le hd_pos hPB_ge
  have hL_nonneg : 0 ≤ weylConst γ (d - 1) := weylConst_nonneg γ
  have hmul : surfaceConst γ d * (perimeter (unitBall d)).toReal ≤
      1 / 4 * weylConst γ (d - 1) * (perimeter (unitBall d)).toReal := by
    calc surfaceConst γ d * (perimeter (unitBall d)).toReal
        ≤ 1 / 4 * weylConst γ (d - 1) * ((d : ℝ) / unitRadius d) := by linarith
      _ ≤ 1 / 4 * weylConst γ (d - 1) * (perimeter (unitBall d)).toReal :=
          mul_le_mul_of_nonneg_left hPB_ge (mul_nonneg (by norm_num) hL_nonneg)
  exact le_of_mul_le_mul_right hmul hPB_pos

/-- **Theorem 1.2 (iii)**. -/
theorem surfaceConst_eq [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 3 / 2 ≤ γ) (hDG : DeGiorgiStructure d)
    (hFL : FrankLarsonBall γ d) (hLW : LaptevWeidl γ (d - 1)) :
    surfaceConst γ d = 1 / 4 * weylConst γ (d - 1) :=
  le_antisymm (surfaceConst_le_quarter hd (by linarith) hDG hFL) (surfaceConst_ge hd hγ hLW)

/-- **Theorem 1.4**, second part. -/
theorem lower_semicontinuity_weyl [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 3 / 2 ≤ γ) (hDG : DeGiorgiStructure d)
    (hLW : LaptevWeidl γ (d - 1)) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hvol : volume Ω ≠ ⊤) :
    limsup (fun lam : ℝ => ((lam ^ (-γ - (d - 1) / 2) *
        (rieszMean γ Ω lam - weylConst γ d * lam ^ (γ + d / 2) * volume.real Ω) : ℝ) : EReal)) atTop
      ≤ -(((1 / 4 * weylConst γ (d - 1) : ℝ) : EReal) * (perimeter Ω : EReal)) := by
  set F : ℝ → EReal := fun lam => ((lam ^ (-γ - ((d : ℝ) - 1) / 2) *
    (rieszMean γ Ω lam - weylConst γ d * lam ^ (γ + (d : ℝ) / 2) * volume.real Ω) : ℝ) : EReal)
  set rhs : EReal := -(((1 / 4 * weylConst γ (d - 1) : ℝ) : EReal) * (perimeter Ω : EReal))
  by_contra hnot
  have hlt : rhs < limsup F atTop := lt_of_not_ge hnot
  obtain ⟨a, ha1, ha2⟩ := exists_between hlt
  have hfreq : ∀ n : ℕ, ∃ x : ℝ, (n : ℝ) ≤ x ∧ a < F x := by
    intro n
    by_contra h
    push Not at h
    have hle : limsup F atTop ≤ a := by
      rw [Filter.limsup_eq]
      exact sInf_le (Filter.eventually_atTop.mpr ⟨(n : ℝ), h⟩)
    exact not_lt_of_ge hle ha2
  choose lam hlam_ge hlam_gt using hfreq
  have hlam : Tendsto lam atTop atTop :=
    Filter.tendsto_atTop_mono hlam_ge tendsto_natCast_atTop_atTop
  have ha_le : a ≤ limsup (fun n => F (lam n)) atTop := by
    rw [Filter.limsup_eq]
    refine le_sInf fun b hb => ?_
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hb
    exact le_trans (hlam_gt n).le (hn n le_rfl)
  have hls := lower_semicontinuity hd (by linarith) hDG hlam
    (Ω := fun _ => Ω) (fun _ => hΩ) (fun _ => hne)
    (C₀ := volume.real Ω) (fun _ => by
      change volume Ω ≤ ENNReal.ofReal (volume Ω).toReal
      rw [ENNReal.ofReal_toReal hvol])
    hΩ.measurableSet (fun r => by simp [symmDiff_self])
  have hP0 : (0 : EReal) ≤ (perimeter Ω : EReal) := EReal.coe_ennreal_nonneg (perimeter Ω)
  have hle_rhs : -((surfaceConst γ d : EReal) * (perimeter Ω : EReal)) ≤ rhs := by
    rw [EReal.neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr (surfaceConst_ge hd hγ hLW)) hP0
  exact not_le_of_gt ha1 (ha_le.trans (hls.trans hle_rhs))

end OptimalBalls

end
