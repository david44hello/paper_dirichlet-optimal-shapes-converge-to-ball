-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.CellBasic

/-! # Cubes along the faces of a convex polytope -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- The polytope `{x | x·ν_k < a_k for all k}`. -/
def poly {m : ℕ} (ν : Fin m → E d) (a : Fin m → ℝ) : Set (E d) := {x | ∀ k, inner ℝ x (ν k) < a k}

/-- The product of the wall profiles of all faces of `R Π`. -/
def polyWall {m : ℕ} (ν : Fin m → E d) (a : Fin m → ℝ) (R : ℝ) (x : E d) : ℝ :=
  ∏ k, wall (inner ℝ x (ν k) - R * a k)

/-- The layer of thickness one at the `k`-th face of `R Π`, away from the other faces. -/
def faceLayer {m : ℕ} (ν : Fin m → E d) (a : Fin m → ℝ) (R : ℝ) (k : Fin m) : Set (E d) :=
  {x | R * a k - 1 < inner ℝ x (ν k) ∧ inner ℝ x (ν k) < R * a k ∧ ∀ l, l ≠ k → inner ℝ x (ν l) < R * a l - 1}

private lemma inner_single_one (x : E d) (i : Fin d) :
    inner ℝ x (EuclideanSpace.single i 1) = x i := by
  simp [EuclideanSpace.inner_single_right]

private lemma norm_sq_eq_sum (x : E d) : ‖x‖ ^ 2 = ∑ k : Fin d, (x k) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_sum (x y : E d) : inner ℝ x y = ∑ k : Fin d, x k * y k := by
  have h1 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right]
    rw [real_inner_comm y x]
    ring
  have h2 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (∑ k : Fin d, x k * y k) + ‖y‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum, norm_sq_eq_sum]
    have hexp : ∑ k : Fin d, ((x + y) k) ^ 2 = ∑ k : Fin d, ((x k) ^ 2 + 2 * (x k * y k) + (y k) ^ 2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PiLp.add_apply]
      ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

private lemma single_coord (i j : Fin d) :
    (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by
  let f : Fin d → ℝ := fun k => if k = j then 1 else 0
  let x : E d := MeasurableEquiv.toLp 2 (Fin d → ℝ) f
  have hx : ∀ k, x k = f k := fun k =>
    congrFun ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm_apply_apply f) k
  have h1 : inner ℝ x (EuclideanSpace.single i 1) = if i = j then 1 else 0 := by
    rw [inner_single_one, hx]
  have h2 : inner ℝ x (EuclideanSpace.single i 1) = (EuclideanSpace.single i 1) j := by
    rw [inner_eq_sum, Finset.sum_eq_single j]
    · rw [hx]; simp [f]
    · intro k _ hkj; rw [hx]; simp [f, hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [← h2, h1]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h']

private lemma norm_single_one (i : Fin d) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum, Finset.sum_eq_single i]
    · rw [single_coord]; simp
    · intro k _ hki; rw [single_coord]; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

private lemma continuous_coord (i : Fin d) : Continuous (fun x : E d => x i) := by
  have h : (fun x : E d => x i) = fun x => inner ℝ x (EuclideanSpace.single i 1) :=
    funext fun x => (inner_single_one x i).symm
  rw [h]
  exact continuous_id.inner continuous_const

private lemma inner_map_eq {U : E d ≃ₗᵢ[ℝ] E d} {v : E d} {i : Fin d}
    (hU : U (EuclideanSpace.single i 1) = v) (x : E d) :
    (U.symm x) i = inner ℝ x v := by
  rw [← inner_single_one, ← U.inner_map_map, U.apply_symm_apply, hU]

private def householderFun (u v : E d) (x : E d) : E d :=
  if u = v then x else x - (2 * inner ℝ x (u - v) / ‖u - v‖ ^ 2) • (u - v)

private lemma householderFun_add (u v x y : E d) :
    householderFun u v (x + y) = householderFun u v x + householderFun u v y := by
  by_cases h : u = v
  · simp [householderFun, h]
  · simp only [householderFun, h, ↓reduceIte, inner_add_left, mul_add, add_div, add_smul]
    abel

private lemma householderFun_smul (u v : E d) (c : ℝ) (x : E d) :
    householderFun u v (c • x) = c • householderFun u v x := by
  by_cases h : u = v
  · simp [householderFun, h]
  · simp only [householderFun, h, ↓reduceIte, real_inner_smul_left, smul_sub, smul_smul]
    have hcoeff : 2 * (c * inner ℝ x (u - v)) / ‖u - v‖ ^ 2 =
        c * (2 * inner ℝ x (u - v) / ‖u - v‖ ^ 2) := by ring
    rw [hcoeff]

private lemma householderFun_invol (u v x : E d) :
    householderFun u v (householderFun u v x) = x := by
  by_cases h : u = v
  · simp [householderFun, h]
  · have hw : u - v ≠ 0 := sub_ne_zero.mpr h
    have hwn : ‖u - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    simp only [householderFun, h, ↓reduceIte]
    have hinner : inner ℝ (x - (2 * inner ℝ x (u - v) / ‖u - v‖ ^ 2) • (u - v)) (u - v) =
        -inner ℝ x (u - v) := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hwn]
      ring
    rw [hinner]
    have hneg : 2 * -inner ℝ x (u - v) / ‖u - v‖ ^ 2 = -(2 * inner ℝ x (u - v) / ‖u - v‖ ^ 2) := by ring
    rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householderFun_norm (u v x : E d) :
    ‖householderFun u v x‖ = ‖x‖ := by
  by_cases h : u = v
  · simp [householderFun, h]
  · have hw : u - v ≠ 0 := sub_ne_zero.mpr h
    have hwn : ‖u - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    simp only [householderFun, h, ↓reduceIte]
    set w : E d := u - v
    set t : ℝ := 2 * inner ℝ x w / ‖w‖ ^ 2
    have hsq : ‖x - t • w‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (x - t • w)]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm x w, real_inner_self_eq_norm_sq w, real_inner_self_eq_norm_sq x]
      simp only [t]
      field_simp [hwn]
      ring
    nlinarith [norm_nonneg (x - t • w), norm_nonneg x]

private lemma householderFun_apply_left {u v : E d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    householderFun u v u = v := by
  by_cases h : u = v
  · simp [householderFun, h]
  · have hw : u - v ≠ 0 := sub_ne_zero.mpr h
    have hwn : ‖u - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    simp only [householderFun, h, ↓reduceIte]
    have hnorm_sq : ‖u - v‖ ^ 2 = 2 * inner ℝ u (u - v) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]
      rw [real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq v, real_inner_comm v u, hu, hv]
      ring
    rw [← hnorm_sq, div_self hwn, one_smul, sub_sub_cancel]

private lemma householderFun_apply_orth {u v x : E d}
    (hxu : inner ℝ x u = 0) (hxv : inner ℝ x v = 0) :
    householderFun u v x = x := by
  by_cases h : u = v
  · simp [householderFun, h]
  · simp [householderFun, h, inner_sub_right, hxu, hxv]

private def householder (u v : E d) : E d ≃ₗᵢ[ℝ] E d where
  toLinearEquiv :=
    { toFun := householderFun u v
      map_add' := householderFun_add u v
      map_smul' := fun c x => by simp only [RingHom.id_apply]; exact householderFun_smul u v c x
      invFun := householderFun u v
      left_inv := householderFun_invol u v
      right_inv := householderFun_invol u v }
  norm_map' := householderFun_norm u v

private lemma exists_frame_two (hd : 2 ≤ d) {ν f : E d} (hν : ‖ν‖ = 1) (hf : ‖f‖ = 1)
    (horth : inner ℝ f ν = 0) :
    ∃ U : E d ≃ₗᵢ[ℝ] E d,
      U (EuclideanSpace.single ⟨0, by omega⟩ 1) = ν ∧
      U (EuclideanSpace.single ⟨1, by omega⟩ 1) = f := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let e0 : E d := EuclideanSpace.single i0 1
  let e1 : E d := EuclideanSpace.single i1 1
  let U1 : E d ≃ₗᵢ[ℝ] E d := householder e0 ν
  have hU1 : U1 e0 = ν := householderFun_apply_left (norm_single_one i0) hν
  let f' : E d := U1.symm f
  have hf'_norm : ‖f'‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hf]
  have hf'_orth : inner ℝ e0 f' = 0 := by
    rw [← U1.inner_map_map, hU1, U1.apply_symm_apply, real_inner_comm, horth]
  have he01_orth : inner ℝ e0 e1 = 0 := by
    simp only [e0, e1]
    rw [inner_single_one, single_coord]
    simp [hi01.symm]
  let U2 : E d ≃ₗᵢ[ℝ] E d := householder e1 f'
  have hU2_0 : U2 e0 = e0 := householderFun_apply_orth he01_orth hf'_orth
  have hU2_1 : U2 e1 = f' := householderFun_apply_left (norm_single_one i1) hf'_norm
  refine ⟨U2.trans U1, ?_, ?_⟩
  · simp only [LinearIsometryEquiv.trans_apply]
    change U1 (U2 e0) = ν
    rw [hU2_0, hU1]
  · simp only [LinearIsometryEquiv.trans_apply]
    change U1 (U2 e1) = f
    rw [hU2_1]
    exact U1.apply_symm_apply f

private lemma volume_rotated_box (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (s : Fin d → Set ℝ)
    (hs : ∀ i, MeasurableSet (s i)) :
    volume {x : E d | ∀ i, (U.symm (x - p)) i ∈ s i} = ∏ i, volume (s i) := by
  have hmp1 : MeasurePreserving (fun x : E d => U.symm (x - p)) volume volume :=
    U.symm.measurePreserving.comp (measurePreserving_sub_right volume p)
  have hmp2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).comp hmp1
  have hmeas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hset : {x : E d | ∀ i, (U.symm (x - p)) i ∈ s i} =
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ∘ (fun x : E d => U.symm (x - p))) ⁻¹'
        (Set.univ.pi s) := by
    ext x
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_univ_pi]
    rfl
  rw [hset, ← Measure.map_apply hmp2.measurable hmeas, hmp2.map_eq, volume_pi_pi]

private lemma volume_hyperplane_zero (U : E d ≃ₗᵢ[ℝ] E d) (r : Fin d) (t : ℝ) :
    volume {x : E d | (U.symm x) r = t} = 0 := by
  let s : Fin d → Set ℝ := fun i => if i = r then {t} else Set.univ
  have hs : ∀ i, MeasurableSet (s i) := fun i => by
    by_cases h : i = r <;> simp [s, h]
  have hset : {x : E d | (U.symm x) r = t} = {x : E d | ∀ i, (U.symm (x - 0)) i ∈ s i} := by
    ext x
    simp only [sub_zero, s]
    constructor
    · intro hx i
      by_cases h : i = r
      · subst h
        simp only [↓reduceIte, mem_singleton_iff]
        exact hx
      · simp [h]
    · intro hx
      simpa using hx r
  rw [hset, volume_rotated_box 0 U s hs]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [s])

theorem exists_frame [NeZero d] {ν : E d} (hν : ‖ν‖ = 1) :
    ∃ U : E d ≃ₗᵢ[ℝ] E d, U (EuclideanSpace.single 0 1) = ν :=
  ⟨householder (EuclideanSpace.single 0 1) ν,
    householderFun_apply_left (norm_single_one 0) hν⟩

/-- The volume of the intersection of two slabs with different directions in a ball of radius `ρ`. -/
theorem two_slabs (hd : 2 ≤ d) {ν ν' : E d} (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) (h1 : ν ≠ ν') (h2 : ν ≠ -ν') (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ α α' : ℝ,
      volume.real {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x ν - α| ≤ b ∧ |inner ℝ x ν' - α'| ≤ b} ≤ C * ρ ^ (d - 2) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  set c : ℝ := inner ℝ ν' ν
  have hc_def : inner ℝ ν' ν = c := rfl
  have hc_symm : inner ℝ ν ν' = c := real_inner_comm ν' ν
  have hc_le : |c| ≤ 1 := by
    have h := abs_real_inner_le_norm ν' ν
    rw [hν', hν, mul_one] at h
    exact h
  have hc_ne_one : c ≠ 1 := by
    intro hEq
    have h0 : ‖ν - ν'‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]
      rw [real_inner_self_eq_norm_sq ν, real_inner_self_eq_norm_sq ν', hc_symm, hc_def, hν, hν']
      linarith
    have h0' : ‖ν - ν'‖ = 0 := by nlinarith [norm_nonneg (ν - ν')]
    exact h1 (sub_eq_zero.mp (norm_eq_zero.mp h0'))
  have hc_ne_neg_one : c ≠ -1 := by
    intro hEq
    have h0 : ‖ν + ν'‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right]
      rw [real_inner_self_eq_norm_sq ν, real_inner_self_eq_norm_sq ν', hc_symm, hc_def, hν, hν']
      linarith
    have h0' : ‖ν + ν'‖ = 0 := by nlinarith [norm_nonneg (ν + ν')]
    exact h2 (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h0'))
  have hc_lt : |c| < 1 := by
    rcases lt_or_eq_of_le hc_le with hlt | heq
    · exact hlt
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp heq with h | h
      · exact absurd h hc_ne_one
      · exact absurd h hc_ne_neg_one
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith [abs_lt.mp hc_lt]
  set s : ℝ := √(1 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1c2
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c2.le
  set f : E d := s⁻¹ • (ν' - c • ν)
  have hf_orth : inner ℝ f ν = 0 := by
    simp only [f, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hc_def, hν]
    ring
  have hf_norm : ‖f‖ = 1 := by
    have hsq : ‖f‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [f, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
      rw [real_inner_self_eq_norm_sq ν', real_inner_self_eq_norm_sq ν, hc_symm, hc_def, hν', hν]
      have hsne : s ≠ 0 := hs_pos.ne'
      have hsimp : s⁻¹ * (s⁻¹ * (1 ^ 2 - c * c) - c * (s⁻¹ * (c - c * 1 ^ 2))) =
          s⁻¹ * s⁻¹ * (1 - c ^ 2) := by ring
      rw [hsimp, ← hs_sq]
      have hmul : s⁻¹ * s⁻¹ * s ^ 2 = (s⁻¹ * s) * (s⁻¹ * s) := by ring
      rw [hmul, inv_mul_cancel₀ hsne, mul_one]
    nlinarith [norm_nonneg f]
  have hν'_eq : ν' = c • ν + s • f := by
    simp only [f, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    abel
  obtain ⟨U, hU0, hU1⟩ := exists_frame_two hd hν hf_norm hf_orth
  set B : ℝ := max b 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hb_le_B : b ≤ B := le_max_left b 1
  set C : ℝ := 2 * B * (4 * B / s) * 2 ^ (d - 2)
  refine ⟨C, by positivity, fun ρ hρ α α' => ?_⟩
  let β : ℝ := (α' - c * α) / s
  let sBox : Fin d → Set ℝ := fun i =>
    if i = i0 then Icc (α - B) (α + B)
    else if i = i1 then Icc (β - 2 * B / s) (β + 2 * B / s)
    else Icc (-ρ) ρ
  have hsBox_meas : ∀ i, MeasurableSet (sBox i) := fun i => by
    dsimp only [sBox]
    split_ifs <;> simp
  let Q : Set (E d) := {x : E d | ∀ i, (U.symm (x - 0)) i ∈ sBox i}
  have hsub : {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x ν - α| ≤ b ∧ |inner ℝ x ν' - α'| ≤ b} ⊆ Q := by
    intro x ⟨hxρ, hxν, hxν'⟩ i
    simp only [sub_zero]
    by_cases hi0 : i = i0
    · subst hi0
      simp only [sBox, ↓reduceIte, mem_Icc]
      rw [inner_map_eq hU0]
      have h := abs_le.mp (hxν.trans hb_le_B)
      constructor <;> linarith
    · by_cases hi1 : i = i1
      · subst hi1
        simp only [sBox, hi0, ↓reduceIte, mem_Icc]
        have hy0 : (U.symm x) i0 = inner ℝ x ν := inner_map_eq hU0 x
        have hy1 : (U.symm x) i1 = inner ℝ x f := inner_map_eq hU1 x
        have hinner' : inner ℝ x ν' = c * (U.symm x) i0 + s * (U.symm x) i1 := by
          rw [hν'_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hy0, hy1]
        have hdiff : s * (U.symm x) i1 - (α' - c * α) =
            (inner ℝ x ν' - α') - c * (inner ℝ x ν - α) := by
          rw [hinner', hy0]; ring
        have habs : |s * (U.symm x) i1 - (α' - c * α)| ≤ 2 * B := by
          calc |s * (U.symm x) i1 - (α' - c * α)|
              = |(inner ℝ x ν' - α') - c * (inner ℝ x ν - α)| := by rw [hdiff]
            _ ≤ |inner ℝ x ν' - α'| + |c * (inner ℝ x ν - α)| := abs_sub _ _
            _ = |inner ℝ x ν' - α'| + |c| * |inner ℝ x ν - α| := by rw [abs_mul]
            _ ≤ B + 1 * B := by
                have h1B : |inner ℝ x ν' - α'| ≤ B := hxν'.trans hb_le_B
                have h2B : |inner ℝ x ν - α| ≤ B := hxν.trans hb_le_B
                nlinarith [abs_nonneg (inner ℝ x ν - α)]
            _ = 2 * B := by ring
        have habs_div : |(U.symm x) i1 - β| ≤ 2 * B / s := by
          have hmul : s * ((U.symm x) i1 - β) = s * (U.symm x) i1 - (α' - c * α) := by
            simp only [β]
            field_simp [hs_pos.ne']
          have h1s : s * |(U.symm x) i1 - β| ≤ 2 * B := by
            rw [← abs_of_pos hs_pos, ← abs_mul, hmul]
            exact habs
          exact (le_div_iff₀ hs_pos).mpr (by linarith)
        have h := abs_le.mp habs_div
        constructor <;> linarith
      · simp only [sBox, hi0, hi1, ↓reduceIte, mem_Icc]
        have hle : |(U.symm x) i| ≤ ρ := by
          calc |(U.symm x) i| = ‖(U.symm x) i‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖U.symm x‖ := PiLp.norm_apply_le (U.symm x) i
            _ = ‖x‖ := U.symm.norm_map x
            _ ≤ ρ := hxρ
        exact abs_le.mp hle
  have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
  have hcard_rest : ((Finset.univ.erase i0).erase i1).card = d - 2 := by
    rw [Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
    omega
  have hbox_vol : volume Q = ENNReal.ofReal (C * ρ ^ (d - 2)) := by
    rw [volume_rotated_box 0 U sBox hsBox_meas]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => volume (sBox i)) (Finset.mem_univ i0)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i0) (fun i => volume (sBox i)) hi1_mem]
    have h0 : volume (sBox i0) = ENNReal.ofReal (2 * B) := by
      simp only [sBox, ↓reduceIte, Real.volume_Icc]
      congr 1; ring
    have h1_vol : volume (sBox i1) = ENNReal.ofReal (4 * B / s) := by
      simp only [sBox, hi01.symm, ↓reduceIte, Real.volume_Icc]
      congr 1; ring
    have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1, volume (sBox i) =
        ENNReal.ofReal (2 * ρ) ^ (d - 2) := by
      have hcongr : ∀ i ∈ (Finset.univ.erase i0).erase i1, volume (sBox i) = ENNReal.ofReal (2 * ρ) := by
        intro i hi
        have hi1' : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hi0' : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp only [sBox, hi0', hi1', ↓reduceIte, Real.volume_Icc]
        congr 1; ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard_rest]
    rw [h0, h1_vol, hrest,
        ← ENNReal.ofReal_pow (by linarith : 0 ≤ 2 * ρ),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * B / s),
        ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * B)]
    congr 1
    simp only [C]
    rw [mul_pow]
    ring
  rw [Measure.real_def]
  calc (volume {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x ν - α| ≤ b ∧ |inner ℝ x ν' - α'| ≤ b}).toReal
      ≤ (volume Q).toReal := ENNReal.toReal_mono (by rw [hbox_vol]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
    _ = C * ρ ^ (d - 2) := by
        rw [hbox_vol, ENNReal.toReal_ofReal (by positivity)]

theorem one_slab (hd : 2 ≤ d) {ν : E d} (hν : ‖ν‖ = 1) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ α : ℝ,
      volume.real {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x ν - α| ≤ b} ≤ C * ρ ^ (d - 1) := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨U, hU⟩ := exists_frame hν
  set B : ℝ := max b 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hb_le_B : b ≤ B := le_max_left b 1
  set C : ℝ := 2 * B * 2 ^ (d - 1)
  refine ⟨C, by positivity, fun ρ hρ α => ?_⟩
  let sBox : Fin d → Set ℝ := fun i =>
    if i = 0 then Icc (α - B) (α + B) else Icc (-ρ) ρ
  have hsBox_meas : ∀ i, MeasurableSet (sBox i) := fun i => by
    by_cases h0 : i = 0 <;> simp [sBox, h0]
  let Q : Set (E d) := {x : E d | ∀ i, (U.symm (x - 0)) i ∈ sBox i}
  have hsub : {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x ν - α| ≤ b} ⊆ Q := by
    intro x ⟨hxρ, hxν⟩ i
    simp only [sub_zero]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [sBox, ↓reduceIte, mem_Icc]
      rw [inner_map_eq hU]
      have h := abs_le.mp (hxν.trans hb_le_B)
      constructor <;> linarith
    · simp only [sBox, hi0, ↓reduceIte, mem_Icc]
      have hle : |(U.symm x) i| ≤ ρ := by
        calc |(U.symm x) i| = ‖(U.symm x) i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖U.symm x‖ := PiLp.norm_apply_le (U.symm x) i
          _ = ‖x‖ := U.symm.norm_map x
          _ ≤ ρ := hxρ
      exact abs_le.mp hle
  have hcard_rest : (Finset.univ.erase (0 : Fin d)).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin d)), Finset.card_fin]
  have hbox_vol : volume Q = ENNReal.ofReal (C * ρ ^ (d - 1)) := by
    rw [volume_rotated_box 0 U sBox hsBox_meas]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => volume (sBox i)) (Finset.mem_univ (0 : Fin d))]
    have h0 : volume (sBox 0) = ENNReal.ofReal (2 * B) := by
      simp only [sBox, ↓reduceIte, Real.volume_Icc]
      congr 1; ring
    have hrest : ∏ i ∈ Finset.univ.erase (0 : Fin d), volume (sBox i) =
        ENNReal.ofReal (2 * ρ) ^ (d - 1) := by
      have hcongr : ∀ i ∈ Finset.univ.erase (0 : Fin d), volume (sBox i) = ENNReal.ofReal (2 * ρ) := by
        intro i hi
        have hi0' : i ≠ 0 := (Finset.mem_erase.mp hi).1
        simp only [sBox, hi0', ↓reduceIte, Real.volume_Icc]
        congr 1; ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard_rest]
    rw [h0, hrest,
        ← ENNReal.ofReal_pow (by linarith : 0 ≤ 2 * ρ),
        ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * B)]
    congr 1
    simp only [C]
    rw [mul_pow]
    ring
  rw [Measure.real_def]
  calc (volume {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x ν - α| ≤ b}).toReal
      ≤ (volume Q).toReal := ENNReal.toReal_mono (by rw [hbox_vol]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
    _ = C * ρ ^ (d - 1) := by
        rw [hbox_vol, ENNReal.toReal_ofReal (by positivity)]

private lemma mem_dilate_poly {m : ℕ} {ν : Fin m → E d} {a : Fin m → ℝ} {R : ℝ} (hR : 0 < R) (x : E d) :
    x ∈ dilate R (poly ν a) ↔ ∀ k, inner ℝ x (ν k) < R * a k := by
  simp only [dilate, poly, Set.mem_ofPred_eq, real_inner_smul_left]
  constructor
  · intro hx k
    exact (inv_mul_lt_iff₀ hR).mp (hx k)
  · intro hx k
    exact (inv_mul_lt_iff₀ hR).mpr (hx k)

private lemma norm_le_of_mem_dilate {m : ℕ} {ν : Fin m → E d} {a : Fin m → ℝ} {R ρ₀ : ℝ}
    (hR : 0 < R) (hρ : ∀ x ∈ poly ν a, ‖x‖ ≤ ρ₀) {x : E d} (hx : x ∈ dilate R (poly ν a)) :
    ‖x‖ ≤ R * ρ₀ := by
  have h := hρ (R⁻¹ • x) hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at h
  exact (inv_mul_le_iff₀ hR).mp h

private lemma norm_le_of_le_mul {m : ℕ} {ν : Fin m → E d} {a : Fin m → ℝ} {R ρ₀ : ℝ}
    (hR : 0 < R) (ha : ∀ k, 0 < a k) (hρ : ∀ x ∈ poly ν a, ‖x‖ ≤ ρ₀) {x : E d}
    (hx : ∀ k, inner ℝ x (ν k) ≤ R * a k) :
    ‖x‖ ≤ 2 * R * ρ₀ := by
  have h2R : 0 < 2 * R := by linarith
  have hmem : (2 * R)⁻¹ • x ∈ poly ν a := by
    intro k
    rw [real_inner_smul_left]
    calc (2 * R)⁻¹ * inner ℝ x (ν k)
        ≤ (2 * R)⁻¹ * (R * a k) := mul_le_mul_of_nonneg_left (hx k) (inv_nonneg.mpr h2R.le)
      _ = a k / 2 := by field_simp [hR.ne']
      _ < a k := half_lt_self (ha k)
  have h := hρ ((2 * R)⁻¹ • x) hmem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2R)] at h
  exact (inv_mul_le_iff₀ h2R).mp h

private lemma norm_sub_lt_of_mem_cubeAt (hd : 2 ≤ d) {S : ℝ} (hS : 1 ≤ S)
    {p : E d} {U : E d ≃ₗᵢ[ℝ] E d} {x : E d} (hx : x ∈ cubeAt p U S) :
    ‖x - p‖ < √(d : ℝ) * S := by
  set y : E d := U.symm (x - p)
  have hy_norm : ‖x - p‖ = ‖y‖ := (U.symm.norm_map (x - p)).symm
  rw [hy_norm, EuclideanSpace.norm_eq]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum : ∑ i : Fin d, ‖y i‖ ^ 2 < ∑ _ : Fin d, S ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
    rw [Real.norm_eq_abs]
    have hi : |y i| < S := hx i
    nlinarith [abs_nonneg (y i)]
  have hsum_eq : ∑ _ : Fin d, S ^ 2 = (d : ℝ) * S ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hsum
  calc √(∑ i : Fin d, ‖y i‖ ^ 2)
      < √((d : ℝ) * S ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _) hsum
    _ = √(d : ℝ) * √(S ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (S ^ 2)
    _ = √(d : ℝ) * S := by rw [Real.sqrt_sq (by linarith)]

private def gridVec [NeZero d] (S R ak : ℝ) (z : Fin d → ℤ) : E d :=
  ∑ r : Fin d, (if r = 0 then R * ak else 2 * S * (z r : ℝ)) • EuclideanSpace.single r 1

private lemma gridVec_apply [NeZero d] (S R ak : ℝ) (z : Fin d → ℤ) (i : Fin d) :
    gridVec S R ak z i = if i = 0 then R * ak else 2 * S * (z i : ℝ) := by
  rw [← inner_single_one]
  simp only [gridVec, sum_inner, real_inner_smul_left]
  rw [Finset.sum_eq_single i]
  · rw [inner_single_one, single_coord]
    simp
  · intro r _ hri
    rw [inner_single_one, single_coord]
    simp [hri.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma prod_le_one_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma polyWall_contDiff {m : ℕ} (ν : Fin m → E d) (a : Fin m → ℝ) (R : ℝ) :
    ContDiff ℝ ∞ (polyWall ν a R) := by
  have hfac : ∀ k : Fin m, ContDiff ℝ ∞ (fun x : E d => wall (inner ℝ x (ν k) - R * a k)) := fun k => by
    have haff : ContDiff ℝ ∞ (fun x : E d => inner ℝ x (ν k) - R * a k) := by
      have heq : (fun x : E d => inner ℝ x (ν k) - R * a k) = fun x => innerSL ℝ (ν k) x - R * a k := by
        ext x; rw [real_inner_comm]; simp
      rw [heq]
      exact (innerSL ℝ (ν k)).contDiff.sub contDiff_const
    exact contDiff_wall.comp haff
  have hprod : ∀ s : Finset (Fin m), ContDiff ℝ ∞ (fun x : E d => ∏ k ∈ s, wall (inner ℝ x (ν k) - R * a k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : E d => (1 : ℝ)))
    | insert k s hk ih =>
      have heq : (fun x : E d => ∏ j ∈ insert k s, wall (inner ℝ x (ν j) - R * a j)) =
          fun x => wall (inner ℝ x (ν k) - R * a k) * ∏ j ∈ s, wall (inner ℝ x (ν j) - R * a j) := by
        ext x; exact Finset.prod_insert hk
      rw [heq]
      exact (hfac k).mul ih
  exact hprod Finset.univ

private lemma polyWall_nonneg {m : ℕ} (ν : Fin m → E d) (a : Fin m → ℝ) (R : ℝ) (x : E d) :
    0 ≤ polyWall ν a R x :=
  Finset.prod_nonneg fun _ _ => wall_nonneg _

private lemma polyWall_le_one {m : ℕ} (ν : Fin m → E d) (a : Fin m → ℝ) (R : ℝ) (x : E d) :
    polyWall ν a R x ≤ 1 :=
  prod_le_one_of_nonneg Finset.univ _ (fun _ _ => wall_nonneg _) (fun _ _ => wall_le_one _)

private lemma polyWall_gradSq_le {m : ℕ} {ν : Fin m → E d} (hν : ∀ k, ‖ν k‖ = 1)
    (a : Fin m → ℝ) (R : ℝ) {C_w : ℝ} (hCw_pos : 0 < C_w) (hCw : ∀ s, |deriv wall s| ≤ C_w)
    (x : E d) :
    gradSq (polyWall ν a R) x ≤ (d : ℝ) * ((m : ℝ) * C_w) ^ 2 := by
  let g : Fin m → E d → ℝ := fun k y => wall (inner ℝ y (ν k) - R * a k)
  have h_w1 : ContDiff ℝ 1 wall := contDiff_wall.of_le (by
    rw [← WithTop.coe_one]
    exact WithTop.coe_le_coe.mpr le_top)
  have hg_deriv : ∀ k : Fin m, ∃ L : E d →L[ℝ] ℝ, HasFDerivAt (g k) L x ∧ ∀ v, |L v| ≤ C_w * ‖v‖ := by
    intro k
    have h_aff : HasFDerivAt (fun y : E d => inner ℝ y (ν k) - R * a k) (innerSL ℝ (ν k)) x := by
      have heq : (fun y : E d => inner ℝ y (ν k) - R * a k) = fun y => innerSL ℝ (ν k) y - R * a k := by
        ext y; rw [real_inner_comm]; simp
      rw [heq]
      exact (innerSL ℝ (ν k)).hasFDerivAt.sub_const (R * a k)
    have h_w : HasDerivAt wall (deriv wall (inner ℝ x (ν k) - R * a k)) (inner ℝ x (ν k) - R * a k) :=
      (h_w1.differentiable (by simp) _).hasDerivAt
    let L : E d →L[ℝ] ℝ :=
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv wall (inner ℝ x (ν k) - R * a k))).comp
        (innerSL ℝ (ν k))
    have hcomp := HasFDerivAt.comp x h_w.hasFDerivAt h_aff
    refine ⟨L, hcomp, fun v => ?_⟩
    have hLv : L v = inner ℝ (ν k) v * deriv wall (inner ℝ x (ν k) - R * a k) := by
      simp [L]
    rw [hLv, abs_mul]
    calc |inner ℝ (ν k) v| * |deriv wall (inner ℝ x (ν k) - R * a k)|
        ≤ (‖ν k‖ * ‖v‖) * C_w :=
          mul_le_mul (abs_real_inner_le_norm (ν k) v) (hCw _) (abs_nonneg _) (by positivity)
      _ = C_w * ‖v‖ := by rw [hν k]; ring
  have hprod : ∀ s : Finset (Fin m), ∃ L : E d →L[ℝ] ℝ,
      HasFDerivAt (fun y : E d => ∏ k ∈ s, g k y) L x ∧ ∀ v, |L v| ≤ (s.card : ℝ) * C_w * ‖v‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ?_, fun v => by simp⟩
      simpa using (hasFDerivAt_const (1 : ℝ) x)
    | insert k s hk ih =>
      obtain ⟨L_k, hL_k, hL_k_bd⟩ := hg_deriv k
      obtain ⟨L_P, hL_P, hL_P_bd⟩ := ih
      let P : E d → ℝ := fun y => ∏ j ∈ s, g j y
      have hgk_abs : |g k x| ≤ 1 := by
        rw [abs_of_nonneg (wall_nonneg _)]
        exact wall_le_one _
      have hP_nonneg : 0 ≤ P x := Finset.prod_nonneg fun _ _ => wall_nonneg _
      have hP_le : P x ≤ 1 := prod_le_one_of_nonneg s _ (fun _ _ => wall_nonneg _) (fun _ _ => wall_le_one _)
      have hP_abs : |P x| ≤ 1 := by rw [abs_of_nonneg hP_nonneg]; exact hP_le
      have hsmul := hL_k.smul hL_P
      have heq : (fun y : E d => ∏ j ∈ insert k s, g j y) = fun y => g k y • P y := by
        ext y; rw [Finset.prod_insert hk, smul_eq_mul]
      rw [heq]
      refine ⟨g k x • L_P + L_k.smulRight (P x), hsmul, fun v => ?_⟩
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      have hcard : ((insert k s).card : ℝ) = (s.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem hk]; push_cast; ring
      rw [hcard]
      calc |g k x * L_P v + L_k v * P x|
          ≤ |g k x * L_P v| + |L_k v * P x| := abs_add_le _ _
        _ = |g k x| * |L_P v| + |L_k v| * |P x| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * ((s.card : ℝ) * C_w * ‖v‖) + (C_w * ‖v‖) * 1 := by
            have h1 := mul_le_mul hgk_abs (hL_P_bd v) (abs_nonneg _) zero_le_one
            have h2 := mul_le_mul (hL_k_bd v) hP_abs (abs_nonneg _) (by positivity)
            linarith
        _ = ((s.card : ℝ) + 1) * C_w * ‖v‖ := by ring
  obtain ⟨L, hL, hL_bd⟩ := hprod Finset.univ
  have hfderiv : fderiv ℝ (polyWall ν a R) x = L := hL.fderiv
  have hpd_sq : ∀ i : Fin d, ‖pd i (polyWall ν a R) x‖ ^ 2 ≤ ((m : ℝ) * C_w) ^ 2 := by
    intro i
    simp only [pd, hfderiv, Real.norm_eq_abs]
    have hi : |L (EuclideanSpace.single i 1)| ≤ (m : ℝ) * C_w := by
      have h := hL_bd (EuclideanSpace.single i 1)
      rw [Finset.card_univ, Fintype.card_fin, norm_single_one, mul_one] at h
      exact h
    nlinarith [abs_nonneg (L (EuclideanSpace.single i 1))]
  calc gradSq (polyWall ν a R) x
      = ∑ i : Fin d, ‖pd i (polyWall ν a R) x‖ ^ 2 := rfl
    _ ≤ ∑ _ : Fin d, ((m : ℝ) * C_w) ^ 2 := Finset.sum_le_sum fun i _ => hpd_sq i
    _ = (d : ℝ) * ((m : ℝ) * C_w) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma polyWall_eq_one_locally {m : ℕ} (ν : Fin m → E d) (a : Fin m → ℝ) (R : ℝ) {x : E d}
    (hx : ∀ k, inner ℝ x (ν k) < R * a k - 1) :
    gradSq (polyWall ν a R) x + (1 - polyWall ν a R x ^ 2) = 0 := by
  let V : Set (E d) := ⋂ k : Fin m, {y : E d | inner ℝ y (ν k) < R * a k - 1}
  have hV_open : IsOpen V :=
    isOpen_iInter_of_finite fun k => isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hxV : x ∈ V := Set.mem_iInter.mpr hx
  have h_ev : polyWall ν a R =ᶠ[𝓝 x] fun _ : E d => (1 : ℝ) := by
    filter_upwards [hV_open.mem_nhds hxV] with y hy
    have hyk : ∀ k, inner ℝ y (ν k) < R * a k - 1 := Set.mem_iInter.mp hy
    refine Finset.prod_eq_one fun k _ => wall_eq_one ?_
    linarith [hyk k]
  have hval : polyWall ν a R x = 1 := h_ev.eq_of_nhds
  have hfd : fderiv ℝ (polyWall ν a R) x = 0 := by
    rw [h_ev.fderiv_eq]
    exact (hasFDerivAt_const (1 : ℝ) x).fderiv
  have hgs : gradSq (polyWall ν a R) x = 0 := by
    simp [gradSq, pd, hfd]
  rw [hgs, hval]
  ring

theorem poly_cubes [NeZero d] (hd : 2 ≤ d) {S : ℝ} (hS : 1 ≤ S) {m : ℕ} {ν : Fin m → E d} {a : Fin m → ℝ}
    (hν : ∀ k, ‖ν k‖ = 1) (hinj : Function.Injective ν) (ha : ∀ k, 0 < a k)
    (hbdd : Bornology.IsBounded (poly ν a)) :
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∃ (N : Fin m → ℕ) (n : ℕ) (p : Fin n → E d)
      (U : Fin n → E d ≃ₗᵢ[ℝ] E d), n = ∑ k, N k ∧
      Pairwise (fun i j => Disjoint (cubeAt (p i) (U i) S) (cubeAt (p j) (U j) S)) ∧
      (∀ i, ∀ x ∈ cubeAt (p i) (U i) S, (x ∈ dilate R (poly ν a) ↔ x ∈ halfAt (p i) (U i))) ∧
      (∀ i, ∀ x ∈ cubeAt (p i) (U i) S, polyWall ν a R x = wall ((U i).symm (x - p i) 0)) ∧
      (∀ i, (0 : E d) ∉ cubeAt (p i) (U i) S) ∧
      (∀ i, ∀ x ∈ cubeAt (p i) (U i) S, ∃ k, R * a k - C ≤ inner ℝ x (ν k)) ∧
      (∀ k, N k * (2 * S) ^ (d - 1) ≤ volume.real (faceLayer ν a R k)) ∧
      (∫ x in dilate R (poly ν a) \ ⋃ i, cubeAt (p i) (U i) S,
        (gradSq (polyWall ν a R) x + (1 - polyWall ν a R x ^ 2))) ≤ C * R ^ (d - 2) ∧
      (n : ℝ) ≤ C * R ^ (d - 1) := by
  obtain ⟨r₀, hr₀⟩ := hbdd.subset_closedBall (0 : E d)
  set ρ₀ : ℝ := max r₀ 1
  have hρ₀_ge : 1 ≤ ρ₀ := le_max_right r₀ 1
  have hpoly_norm : ∀ x ∈ poly ν a, ‖x‖ ≤ ρ₀ := fun x hx =>
    (mem_closedBall_zero_iff.mp (hr₀ hx)).trans (le_max_left r₀ 1)
  set σ : ℝ := √(d : ℝ) * S
  have hsqrt_ge : 1 ≤ √(d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    simpa using Real.sqrt_le_sqrt hd1
  have hS_le_σ : S ≤ σ := by nlinarith
  have hσ_ge : 1 ≤ σ := hS.trans hS_le_σ
  obtain ⟨C_w, hCw_pos, hCw_spec⟩ := deriv_wall_bound
  have hCw : ∀ s, |deriv wall s| ≤ C_w := fun s => (hCw_spec s).1
  set M_f : ℝ := (d : ℝ) * ((m : ℝ) * C_w) ^ 2 + 1
  have hMf_pos : 0 < M_f := by positivity
  let U_face : Fin m → E d ≃ₗᵢ[ℝ] E d := fun k => (exists_frame (hν k)).choose
  have hU_face : ∀ k, U_face k (EuclideanSpace.single 0 1) = ν k :=
    fun k => (exists_frame (hν k)).choose_spec
  let C₁ : Fin m → ℝ := fun k => (one_slab hd (hν k) 1).choose
  have hC₁_pos : ∀ k, 0 < C₁ k := fun k => (one_slab hd (hν k) 1).choose_spec.1
  have hC₁_bd : ∀ k, ∀ ρ : ℝ, 1 ≤ ρ → ∀ α : ℝ,
      volume.real {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x (ν k) - α| ≤ 1} ≤ C₁ k * ρ ^ (d - 1) :=
    fun k => (one_slab hd (hν k) 1).choose_spec.2
  let pairs : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun kl => ν kl.1 ≠ ν kl.2 ∧ ν kl.1 ≠ -ν kl.2
  let C₂ : Fin m × Fin m → ℝ := fun kl =>
    if h : ν kl.1 ≠ ν kl.2 ∧ ν kl.1 ≠ -ν kl.2 then
      (two_slabs hd (hν kl.1) (hν kl.2) h.1 h.2 (3 * σ + 2)).choose
    else 0
  have hC₂_bd : ∀ kl ∈ pairs, ∀ ρ : ℝ, 1 ≤ ρ → ∀ α α' : ℝ,
      volume.real {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x (ν kl.1) - α| ≤ 3 * σ + 2 ∧
        |inner ℝ x (ν kl.2) - α'| ≤ 3 * σ + 2} ≤ C₂ kl * ρ ^ (d - 2) := by
    intro kl hkl
    have h : ν kl.1 ≠ ν kl.2 ∧ ν kl.1 ≠ -ν kl.2 := (Finset.mem_filter.mp hkl).2
    have hC₂_eq : C₂ kl = (two_slabs hd (hν kl.1) (hν kl.2) h.1 h.2 (3 * σ + 2)).choose := by
      dsimp only [C₂]
      split_ifs
      rfl
    rw [hC₂_eq]
    exact (two_slabs hd (hν kl.1) (hν kl.2) h.1 h.2 (3 * σ + 2)).choose_spec.2
  set R₀ : ℝ := 1 + ∑ k : Fin m, (S + 3 * σ + 3) / a k
  have hR₀_ge : 1 ≤ R₀ := by
    have hsum_nn : 0 ≤ ∑ k : Fin m, (S + 3 * σ + 3) / a k :=
      Finset.sum_nonneg fun k _ => div_nonneg (by linarith) (ha k).le
    linarith
  have hR₀_mul : ∀ k : Fin m, S + 3 * σ + 3 ≤ R₀ * a k := by
    intro k
    have hle : (S + 3 * σ + 3) / a k ≤ R₀ := by
      have hmem : (S + 3 * σ + 3) / a k ≤ ∑ j : Fin m, (S + 3 * σ + 3) / a j :=
        Finset.single_le_sum (fun j _ => div_nonneg (by linarith) (ha j).le) (Finset.mem_univ k)
      linarith
    exact (div_le_iff₀ (ha k)).mp hle
  set C_rem : ℝ := M_f * ∑ kl ∈ pairs, C₂ kl * ρ₀ ^ (d - 2)
  set C_cnt : ℝ := ∑ k : Fin m, C₁ k * ρ₀ ^ (d - 1)
  set C : ℝ := max (max S 1) (max C_rem C_cnt)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right S 1).trans (le_max_left _ _))
  have hS_le_C : S ≤ C := (le_max_left S 1).trans (le_max_left _ _)
  have hCrem_le : C_rem ≤ C := (le_max_left C_rem C_cnt).trans (le_max_right _ _)
  have hCcnt_le : C_cnt ≤ C := (le_max_right C_rem C_cnt).trans (le_max_right _ _)
  refine ⟨C, R₀, hC_pos, hR₀_ge, fun R hR => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (hR₀_ge.trans hR)
  have hR_ge_one : 1 ≤ R := hR₀_ge.trans hR
  have hRa_ge : ∀ k : Fin m, S + 3 * σ + 3 ≤ R * a k := fun k =>
    (hR₀_mul k).trans (mul_le_mul_of_nonneg_right hR (ha k).le)
  let center : Fin m → (Fin d → ℤ) → E d := fun k z => U_face k (gridVec S R (a k) z)
  have hcenter_coord : ∀ k z i,
      ((U_face k).symm (center k z)) i = if i = 0 then R * a k else 2 * S * (z i : ℝ) := by
    intro k z i
    simp only [center, LinearIsometryEquiv.symm_apply_apply]
    exact gridVec_apply S R (a k) z i
  have hcenter_sub_coord : ∀ k z x i,
      ((U_face k).symm (x - center k z)) i =
        if i = 0 then inner ℝ x (ν k) - R * a k else (U_face k).symm x i - 2 * S * (z i : ℝ) := by
    intro k z x i
    rw [map_sub, PiLp.sub_apply, hcenter_coord]
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, inner_map_eq (hU_face k)]
    · simp only [hi, ↓reduceIte]
  have hcenter_inner_self : ∀ k z, inner ℝ (center k z) (ν k) = R * a k := by
    intro k z
    rw [← inner_map_eq (hU_face k), hcenter_coord]
    simp
  set M : ℤ := ⌈R * ρ₀⌉ + 1
  have hM_nonneg : (0 : ℤ) ≤ M := by
    have h0 : (0 : ℤ) ≤ ⌈R * ρ₀⌉ := Int.ceil_nonneg (by positivity)
    omega
  have hRρ_le_M : R * ρ₀ ≤ (M : ℝ) := by
    have h1 : R * ρ₀ ≤ (⌈R * ρ₀⌉ : ℝ) := Int.le_ceil (R * ρ₀)
    have h2 : (M : ℝ) = (⌈R * ρ₀⌉ : ℝ) + 1 := by simp [M]
    linarith
  let boxInt : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-M) M
  let keptPred : Fin m → (Fin d → ℤ) → Prop := fun k z =>
    z 0 = 0 ∧ ∀ l, l ≠ k → inner ℝ (center k z) (ν l) ≤ R * a l - (2 * σ + 2)
  let keptFinset : Fin m → Finset (Fin d → ℤ) := fun k => boxInt.filter (keptPred k)
  have hmem_kept : ∀ k z, z ∈ keptFinset k ↔ keptPred k z := by
    intro k z
    simp only [keptFinset, Finset.mem_filter, and_iff_right_iff_imp]
    intro ⟨hz0, hkl⟩
    rw [Fintype.mem_piFinset]
    intro r
    rw [Finset.mem_Icc]
    by_cases hr : r = 0
    · subst hr
      rw [hz0]
      exact ⟨by omega, hM_nonneg⟩
    · have hle_all : ∀ l, inner ℝ (center k z) (ν l) ≤ R * a l := by
        intro l
        by_cases hlk : l = k
        · subst hlk; rw [hcenter_inner_self]
        · linarith [hkl l hlk]
      have hnorm_c : ‖center k z‖ ≤ 2 * R * ρ₀ := norm_le_of_le_mul hR_pos ha hpoly_norm hle_all
      have hcoord_le : |2 * S * (z r : ℝ)| ≤ 2 * R * ρ₀ := by
        calc |2 * S * (z r : ℝ)|
            = |((U_face k).symm (center k z)) r| := by rw [hcenter_coord]; simp only [hr, ↓reduceIte]
          _ = ‖((U_face k).symm (center k z)) r‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖(U_face k).symm (center k z)‖ := PiLp.norm_apply_le _ r
          _ = ‖center k z‖ := (U_face k).symm.norm_map _
          _ ≤ 2 * R * ρ₀ := hnorm_c
      have hz_abs : |(z r : ℝ)| ≤ R * ρ₀ := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * S)] at hcoord_le
        nlinarith [abs_nonneg (z r : ℝ)]
      have hbounds := abs_le.mp (hz_abs.trans hRρ_le_M)
      constructor
      · exact_mod_cast (by simpa using hbounds.1 : ((-M : ℤ) : ℝ) ≤ (z r : ℝ))
      · exact_mod_cast hbounds.2
  let N : Fin m → ℕ := fun k => (keptFinset k).card
  let allKept : Finset (Σ _ : Fin m, Fin d → ℤ) := Finset.univ.sigma keptFinset
  let n : ℕ := allKept.card
  let eKept : Fin n ≃ {x // x ∈ allKept} := allKept.equivFin.symm
  let p : Fin n → E d := fun i => center (eKept i).1.1 (eKept i).1.2
  let U : Fin n → E d ≃ₗᵢ[ℝ] E d := fun i => U_face (eKept i).1.1
  have hkept_of_i : ∀ i : Fin n, keptPred (eKept i).1.1 (eKept i).1.2 := fun i =>
    (hmem_kept _ _).mp (Finset.mem_sigma.mp (eKept i).2).2
  have hother_face : ∀ {k z}, keptPred k z → ∀ {x}, x ∈ cubeAt (center k z) (U_face k) S →
      ∀ l, l ≠ k → inner ℝ x (ν l) < R * a l - σ - 2 := by
    intro k z hkz x hx l hlk
    have hdist : ‖x - center k z‖ < σ := norm_sub_lt_of_mem_cubeAt hd hS hx
    have hdiff : inner ℝ x (ν l) - inner ℝ (center k z) (ν l) ≤ ‖x - center k z‖ := by
      rw [← inner_sub_left]
      calc inner ℝ (x - center k z) (ν l)
          ≤ |inner ℝ (x - center k z) (ν l)| := le_abs_self _
        _ ≤ ‖x - center k z‖ * ‖ν l‖ := abs_real_inner_le_norm _ _
        _ = ‖x - center k z‖ := by rw [hν l, mul_one]
    linarith [hkz.2 l hlk]
  have hsame_face_disj : ∀ k {z₁ z₂ : Fin d → ℤ}, z₁ 0 = 0 → z₂ 0 = 0 → z₁ ≠ z₂ →
      Disjoint (cubeAt (center k z₁) (U_face k) S) (cubeAt (center k z₂) (U_face k) S) := by
    intro k z₁ z₂ hz₁ hz₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hex : ∃ r : Fin d, z₁ r ≠ z₂ r := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨r, hr⟩ := hex
    have hr0 : r ≠ 0 := by
      intro h0; subst h0; exact hr (hz₁.trans hz₂.symm)
    have h1 : |(U_face k).symm x r - 2 * S * (z₁ r : ℝ)| < S := by
      have := hx₁ r
      rw [hcenter_sub_coord] at this
      simp only [hr0, ↓reduceIte] at this
      exact this
    have h2 : |(U_face k).symm x r - 2 * S * (z₂ r : ℝ)| < S := by
      have := hx₂ r
      rw [hcenter_sub_coord] at this
      simp only [hr0, ↓reduceIte] at this
      exact this
    have hdiff_int : (1 : ℝ) ≤ |(z₁ r : ℝ) - (z₂ r : ℝ)| := by
      have hne_z : z₁ r - z₂ r ≠ 0 := sub_ne_zero.mpr hr
      have h1z : (1 : ℤ) ≤ |z₁ r - z₂ r| := Int.one_le_abs hne_z
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|z₁ r - z₂ r| : ℤ) : ℝ) := by exact_mod_cast h1z
      simpa [Int.cast_abs, Int.cast_sub] using hcast
    have hdist_ge : 2 * S ≤ |2 * S * (z₁ r : ℝ) - 2 * S * (z₂ r : ℝ)| := by
      have heq : 2 * S * (z₁ r : ℝ) - 2 * S * (z₂ r : ℝ) = 2 * S * ((z₁ r : ℝ) - (z₂ r : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_pos (by linarith : 0 < 2 * S)]
      nlinarith
    have hdist_lt : |2 * S * (z₁ r : ℝ) - 2 * S * (z₂ r : ℝ)| < 2 * S := by
      have heq : 2 * S * (z₁ r : ℝ) - 2 * S * (z₂ r : ℝ) =
          ((U_face k).symm x r - 2 * S * (z₂ r : ℝ)) - ((U_face k).symm x r - 2 * S * (z₁ r : ℝ)) := by ring
      rw [heq]
      calc |((U_face k).symm x r - 2 * S * (z₂ r : ℝ)) - ((U_face k).symm x r - 2 * S * (z₁ r : ℝ))|
          ≤ |(U_face k).symm x r - 2 * S * (z₂ r : ℝ)| + |(U_face k).symm x r - 2 * S * (z₁ r : ℝ)| :=
            abs_sub _ _
        _ < S + S := add_lt_add h2 h1
        _ = 2 * S := by ring
    linarith
  -- Conjunct 1: n = ∑ k, N k
  have h1_card : n = ∑ k, N k := Finset.card_sigma Finset.univ keptFinset
  -- Conjunct 2: Pairwise disjointness
  have h2_disj : Pairwise (fun i j => Disjoint (cubeAt (p i) (U i) S) (cubeAt (p j) (U j) S)) := by
    intro i j hij
    have hne_pair : (eKept i).1 ≠ (eKept j).1 := fun h =>
      hij (eKept.injective (Subtype.ext h))
    by_cases hk : (eKept i).1.1 = (eKept j).1.1
    · have hz_ne : (eKept i).1.2 ≠ (eKept j).1.2 := by
        intro hz
        apply hne_pair
        cases hi' : (eKept i).1 with
        | mk k1 z1 =>
          cases hj' : (eKept j).1 with
          | mk k2 z2 =>
            simp only [hi', hj'] at hk hz
            subst hk; subst hz; rfl
      have hdisj := hsame_face_disj (eKept i).1.1 (hkept_of_i i).1 (hkept_of_i j).1 hz_ne
      simpa only [p, U, hk] using hdisj
    · rw [Set.disjoint_left]
      intro x hxi hxj
      have hupper : inner ℝ x (ν (eKept j).1.1) < R * a (eKept j).1.1 - σ - 2 :=
        hother_face (hkept_of_i i) hxi (eKept j).1.1 (Ne.symm hk)
      have hlower_abs : |inner ℝ x (ν (eKept j).1.1) - R * a (eKept j).1.1| < S := by
        have := hxj 0
        rw [hcenter_sub_coord] at this
        simpa using this
      have hlower : R * a (eKept j).1.1 - S < inner ℝ x (ν (eKept j).1.1) := by
        linarith [(abs_lt.mp hlower_abs).1]
      linarith
  -- Conjunct 3: dilate R (poly ν a) ↔ halfAt on each cube
  have h3_half : ∀ i, ∀ x ∈ cubeAt (p i) (U i) S,
      (x ∈ dilate R (poly ν a) ↔ x ∈ halfAt (p i) (U i)) := by
    intro i x hx
    rw [mem_dilate_poly hR_pos]
    simp only [halfAt, halfSpace, Set.mem_ofPred_eq, p, U, hcenter_sub_coord, ↓reduceIte]
    constructor
    · intro h
      linarith [h (eKept i).1.1]
    · intro h l
      by_cases hlk : l = (eKept i).1.1
      · subst hlk; linarith
      · linarith [hother_face (hkept_of_i i) hx l hlk]
  -- Conjunct 4: polyWall = wall (...) on each cube
  have h4_wall : ∀ i, ∀ x ∈ cubeAt (p i) (U i) S,
      polyWall ν a R x = wall ((U i).symm (x - p i) 0) := by
    intro i x hx
    simp only [polyWall, p, U, hcenter_sub_coord, ↓reduceIte]
    rw [Finset.prod_eq_single (eKept i).1.1]
    · intro l _ hlk
      refine wall_eq_one ?_
      linarith [hother_face (hkept_of_i i) hx l hlk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  -- Conjunct 5: 0 ∉ cubeAt
  have h5_zero : ∀ i, (0 : E d) ∉ cubeAt (p i) (U i) S := by
    intro i h0
    have h00 : |((U_face (eKept i).1.1).symm ((0 : E d) - center (eKept i).1.1 (eKept i).1.2)) 0| < S := h0 0
    rw [hcenter_sub_coord] at h00
    simp only [↓reduceIte, inner_zero_left, zero_sub, abs_neg] at h00
    have hpos : 0 < R * a (eKept i).1.1 := mul_pos hR_pos (ha _)
    rw [abs_of_pos hpos] at h00
    linarith [hRa_ge (eKept i).1.1]
  -- Conjunct 6: near a face
  have h6_near : ∀ i, ∀ x ∈ cubeAt (p i) (U i) S, ∃ k, R * a k - C ≤ inner ℝ x (ν k) := by
    intro i x hx
    refine ⟨(eKept i).1.1, ?_⟩
    have hx0 := hx 0
    simp only [p, U, hcenter_sub_coord, ↓reduceIte] at hx0
    linarith [(abs_lt.mp hx0).1, hS_le_C]
  -- Conjunct 7: face count lower bound
  have h7_count : ∀ k, (N k : ℝ) * (2 * S) ^ (d - 1) ≤ volume.real (faceLayer ν a R k) := by
    intro k
    let sSlab : Fin d → Set ℝ := fun r => if r = 0 then Ioo (-1 : ℝ) 0 else Ioo (-S) S
    have hsSlab_meas : ∀ r, MeasurableSet (sSlab r) := fun r => by
      by_cases h0 : r = 0 <;> simp [sSlab, h0]
    let slab : (Fin d → ℤ) → Set (E d) := fun z =>
      {x : E d | ∀ r, ((U_face k).symm (x - center k z)) r ∈ sSlab r}
    have hslab_sub_cube : ∀ z, slab z ⊆ cubeAt (center k z) (U_face k) S := by
      intro z x hx r
      have hr := hx r
      by_cases h0 : r = 0
      · subst h0
        simp only [sSlab, ↓reduceIte, mem_Ioo] at hr
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · simp only [sSlab, h0, ↓reduceIte, mem_Ioo] at hr
        exact abs_lt.mpr hr
    have hslab_sub_face : ∀ z ∈ keptFinset k, slab z ⊆ faceLayer ν a R k := by
      intro z hz x hx
      have hkz : keptPred k z := (hmem_kept k z).mp hz
      have hxc : x ∈ cubeAt (center k z) (U_face k) S := hslab_sub_cube z hx
      have hx0 := hx 0
      simp only [sSlab, ↓reduceIte, hcenter_sub_coord, mem_Ioo] at hx0
      refine ⟨by linarith, by linarith, fun l hlk => ?_⟩
      linarith [hother_face hkz hxc l hlk]
    have hslab_meas : ∀ z ∈ keptFinset k, MeasurableSet (slab z) := by
      intro z _
      have hset : slab z = ⋂ r : Fin d, {x : E d | ((U_face k).symm (x - center k z)) r ∈ sSlab r} := by
        ext x; simp [slab]
      rw [hset]
      refine MeasurableSet.iInter fun r => ?_
      have hcont : Continuous (fun x : E d => ((U_face k).symm (x - center k z)) r) :=
        (continuous_coord r).comp ((U_face k).symm.continuous.comp (continuous_id.sub continuous_const))
      exact hcont.measurable (hsSlab_meas r)
    have hslab_disj : (keptFinset k : Set (Fin d → ℤ)).PairwiseDisjoint slab := by
      intro z₁ hz₁ z₂ hz₂ hne
      have hkz₁ := (hmem_kept k z₁).mp hz₁
      have hkz₂ := (hmem_kept k z₂).mp hz₂
      exact (hsame_face_disj k hkz₁.1 hkz₂.1 hne).mono (hslab_sub_cube z₁) (hslab_sub_cube z₂)
    have hslab_vol : ∀ z, volume (slab z) = ENNReal.ofReal ((2 * S) ^ (d - 1)) := by
      intro z
      rw [volume_rotated_box (center k z) (U_face k) sSlab hsSlab_meas]
      rw [← Finset.mul_prod_erase Finset.univ (fun r => volume (sSlab r)) (Finset.mem_univ (0 : Fin d))]
      have h0 : volume (sSlab 0) = 1 := by
        simp only [sSlab, ↓reduceIte, Real.volume_Ioo, sub_neg_eq_add, zero_add, ENNReal.ofReal_one]
      have hcard_rest : (Finset.univ.erase (0 : Fin d)).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin d)), Finset.card_fin]
      have hrest : ∏ r ∈ Finset.univ.erase (0 : Fin d), volume (sSlab r) =
          ENNReal.ofReal (2 * S) ^ (d - 1) := by
        have hcongr : ∀ r ∈ Finset.univ.erase (0 : Fin d), volume (sSlab r) = ENNReal.ofReal (2 * S) := by
          intro r hr
          have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
          simp only [sSlab, hr0, ↓reduceIte, Real.volume_Ioo]
          congr 1; ring
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard_rest]
      rw [h0, one_mul, hrest, ← ENNReal.ofReal_pow (by linarith : 0 ≤ 2 * S)]
    have hface_sub_ball : faceLayer ν a R k ⊆ Metric.closedBall 0 (R * ρ₀) := by
      intro x ⟨_, hxk, hxl⟩
      rw [mem_closedBall_zero_iff]
      refine norm_le_of_mem_dilate hR_pos hpoly_norm ((mem_dilate_poly hR_pos x).mpr fun l => ?_)
      by_cases hlk : l = k
      · subst hlk; exact hxk
      · linarith [hxl l hlk]
    have hface_ne_top : volume (faceLayer ν a R k) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hface_sub_ball) (isCompact_closedBall 0 (R * ρ₀)).measure_lt_top)
    have hle_vol : ∑ z ∈ keptFinset k, volume (slab z) ≤ volume (faceLayer ν a R k) := by
      rw [← measure_biUnion_finset hslab_disj hslab_meas]
      exact measure_mono (Set.iUnion₂_subset hslab_sub_face)
    have hle_real := ENNReal.toReal_mono hface_ne_top hle_vol
    rw [ENNReal.toReal_sum fun z _ => by rw [hslab_vol]; exact ENNReal.ofReal_ne_top] at hle_real
    have hsum_eq : ∑ z ∈ keptFinset k, (volume (slab z)).toReal = (N k : ℝ) * (2 * S) ^ (d - 1) := by
      have hcongr : ∀ z ∈ keptFinset k, (volume (slab z)).toReal = (2 * S) ^ (d - 1) := fun z _ => by
        rw [hslab_vol, ENNReal.toReal_ofReal (by positivity)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq, ← Measure.real_def] at hle_real
    exact hle_real
  -- Conjunct 8: integral bound on the remainder
  have h8_int : (∫ x in dilate R (poly ν a) \ ⋃ i, cubeAt (p i) (U i) S,
      (gradSq (polyWall ν a R) x + (1 - polyWall ν a R x ^ 2))) ≤ C * R ^ (d - 2) := by
    let Ω_rem : Set (E d) := dilate R (poly ν a) \ ⋃ i, cubeAt (p i) (U i) S
    let f : E d → ℝ := fun x => gradSq (polyWall ν a R) x + (1 - polyWall ν a R x ^ 2)
    have hf_cont : Continuous f := by
      have hcd1 : ContDiff ℝ 1 (polyWall ν a R) := (polyWall_contDiff ν a R).of_le (by
        rw [← WithTop.coe_one]
        exact WithTop.coe_le_coe.mpr le_top)
      have hfd_cont : Continuous (fderiv ℝ (polyWall ν a R)) := hcd1.continuous_fderiv (by simp)
      have hgs_cont : Continuous (gradSq (polyWall ν a R)) :=
        continuous_finsetSum Finset.univ fun i _ => ((hfd_cont.clm_apply continuous_const).norm.pow 2)
      exact hgs_cont.add (continuous_const.sub ((polyWall_contDiff ν a R).continuous.pow 2))
    have hf_le : ∀ x, f x ≤ M_f := by
      intro x
      have h1 := polyWall_gradSq_le hν a R hCw_pos hCw x
      have h2 : 0 ≤ polyWall ν a R x ^ 2 := sq_nonneg _
      simp only [f, M_f]
      linarith
    have hΩ_sub_ball : Ω_rem ⊆ Metric.closedBall 0 (R * ρ₀) := fun x hx =>
      mem_closedBall_zero_iff.mpr (norm_le_of_mem_dilate hR_pos hpoly_norm hx.1)
    have hΩ_meas : MeasurableSet Ω_rem := by
      have hdil_open : IsOpen (dilate R (poly ν a)) := by
        have hset : dilate R (poly ν a) = ⋂ k : Fin m, {x : E d | inner ℝ x (ν k) < R * a k} := by
          ext x; simp [mem_dilate_poly hR_pos]
        rw [hset]
        exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_id.inner continuous_const) continuous_const
      have hcube_open : ∀ i, IsOpen (cubeAt (p i) (U i) S) := fun i => by
        have hset : cubeAt (p i) (U i) S = ⋂ r : Fin d, {x : E d | |((U i).symm (x - p i)) r| < S} := by
          ext x; simp [cubeAt, cube]
        rw [hset]
        exact isOpen_iInter_of_finite fun r =>
          isOpen_lt (((continuous_coord r).comp ((U i).symm.continuous.comp (continuous_id.sub continuous_const))).abs)
            continuous_const
      exact hdil_open.measurableSet.diff (MeasurableSet.iUnion fun i => (hcube_open i).measurableSet)
    have hf_int : IntegrableOn f Ω_rem volume :=
      (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (R * ρ₀))).mono_set hΩ_sub_ball
    let S_kl : Fin m × Fin m → Set (E d) := fun kl =>
      {x : E d | ‖x‖ ≤ R * ρ₀ ∧ |inner ℝ x (ν kl.1) - R * a kl.1| ≤ 3 * σ + 2 ∧
        |inner ℝ x (ν kl.2) - R * a kl.2| ≤ 3 * σ + 2}
    let B : Set (E d) := ⋃ kl ∈ pairs, S_kl kl
    have hS_meas : ∀ kl, MeasurableSet (S_kl kl) := fun kl => by
      have hc1 : IsClosed {x : E d | ‖x‖ ≤ R * ρ₀} := isClosed_le continuous_norm continuous_const
      have hc2 : IsClosed {x : E d | |inner ℝ x (ν kl.1) - R * a kl.1| ≤ 3 * σ + 2} :=
        isClosed_le (((continuous_id.inner continuous_const).sub continuous_const).abs) continuous_const
      have hc3 : IsClosed {x : E d | |inner ℝ x (ν kl.2) - R * a kl.2| ≤ 3 * σ + 2} :=
        isClosed_le (((continuous_id.inner continuous_const).sub continuous_const).abs) continuous_const
      exact (hc1.inter (hc2.inter hc3)).measurableSet
    have hB_meas : MeasurableSet B :=
      MeasurableSet.biUnion pairs.countable_toSet fun kl _ => hS_meas kl
    have hS_sub_ball : ∀ kl, S_kl kl ⊆ Metric.closedBall 0 (R * ρ₀) := fun kl x hx =>
      mem_closedBall_zero_iff.mpr hx.1
    have hS_ne_top : ∀ kl, volume (S_kl kl) ≠ ⊤ := fun kl =>
      ne_of_lt (lt_of_le_of_lt (measure_mono (hS_sub_ball kl)) (isCompact_closedBall 0 (R * ρ₀)).measure_lt_top)
    let N_null : Set (E d) :=
      (⋃ (k : Fin m) (r : Fin d) (z : ℤ), {x : E d | (U_face k).symm x r = (2 * (z : ℝ) + 1) * S}) ∪
      (⋃ k : Fin m, {x : E d | (U_face k).symm x 0 = R * a k - 1})
    have hN_null : volume N_null = 0 := by
      refine measure_union_null ?_ ?_
      · exact measure_iUnion_null fun k => measure_iUnion_null fun r => measure_iUnion_null fun z =>
          volume_hyperplane_zero (U_face k) r ((2 * (z : ℝ) + 1) * S)
      · exact measure_iUnion_null fun k => volume_hyperplane_zero (U_face k) 0 (R * a k - 1)
    have h_ae_not_null : ∀ᵐ x ∂volume, x ∉ N_null := by
      rw [ae_iff]
      simpa using hN_null
    have h_ae : ∀ᵐ x ∂(volume.restrict Ω_rem), f x ≤ B.indicator (fun _ => M_f) x := by
      rw [ae_restrict_iff' hΩ_meas]
      filter_upwards [h_ae_not_null] with x hxN hxΩ
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]
        exact hf_le x
      · rw [Set.indicator_of_notMem hxB]
        suffices hall : ∀ k, inner ℝ x (ν k) < R * a k - 1 by
          exact le_of_eq (polyWall_eq_one_locally ν a R hall)
        by_contra hnot
        push Not at hnot
        obtain ⟨k, hxk⟩ := hnot
        have hx_dil : ∀ l, inner ℝ x (ν l) < R * a l := (mem_dilate_poly hR_pos x).mp hxΩ.1
        have hx_norm : ‖x‖ ≤ R * ρ₀ := norm_le_of_mem_dilate hR_pos hpoly_norm hxΩ.1
        have hx_not_bdry : inner ℝ x (ν k) ≠ R * a k - 1 := by
          intro heq
          apply hxN
          refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)
          change (U_face k).symm x 0 = R * a k - 1
          rw [inner_map_eq (hU_face k)]
          exact heq
        let z : Fin d → ℤ := fun r => if r = 0 then 0 else ⌊(U_face k).symm x r / (2 * S) + 1 / 2⌋
        have hz0 : z 0 = 0 := by simp [z]
        have hx_in_cube : x ∈ cubeAt (center k z) (U_face k) S := by
          intro r
          rw [hcenter_sub_coord]
          by_cases hr : r = 0
          · subst hr
            simp only [↓reduceIte]
            have hlt1 : R * a k - 1 < inner ℝ x (ν k) := lt_of_le_of_ne hxk hx_not_bdry.symm
            exact abs_lt.mpr ⟨by linarith, by linarith [hx_dil k]⟩
          · simp only [hr, ↓reduceIte]
            set y : ℝ := (U_face k).symm x r
            set zr : ℤ := ⌊y / (2 * S) + 1 / 2⌋
            have hzr_eq : z r = zr := by simp [z, hr, zr, y]
            rw [hzr_eq]
            have hfl1 : (zr : ℝ) ≤ y / (2 * S) + 1 / 2 := Int.floor_le _
            have hfl2 : y / (2 * S) + 1 / 2 < (zr : ℝ) + 1 := Int.lt_floor_add_one _
            have h2S : 0 < 2 * S := by linarith
            have hmul1 : (zr : ℝ) * (2 * S) ≤ (y / (2 * S) + 1 / 2) * (2 * S) :=
              mul_le_mul_of_nonneg_right hfl1 h2S.le
            have hmul2 : (y / (2 * S) + 1 / 2) * (2 * S) < ((zr : ℝ) + 1) * (2 * S) :=
              mul_lt_mul_of_pos_right hfl2 h2S
            have hsimp : (y / (2 * S) + 1 / 2) * (2 * S) = y + S := by
              rw [add_mul, div_mul_cancel₀ y h2S.ne']
              ring
            rw [hsimp] at hmul1 hmul2
            have hne_odd : y - 2 * S * (zr : ℝ) ≠ -S := by
              intro heq
              apply hxN
              refine Or.inl (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨zr - 1, ?_⟩⟩⟩)
              change y = (2 * ((zr - 1 : ℤ) : ℝ) + 1) * S
              push_cast
              linarith
            exact abs_lt.mpr ⟨lt_of_le_of_ne (by linarith) hne_odd.symm, by linarith⟩
        have hz_not_kept : z ∉ keptFinset k := by
          intro hzk
          have hmem_all : (⟨k, z⟩ : Σ _ : Fin m, Fin d → ℤ) ∈ allKept :=
            Finset.mem_sigma.mpr ⟨Finset.mem_univ k, hzk⟩
          let i : Fin n := allKept.equivFin ⟨⟨k, z⟩, hmem_all⟩
          have heqi : eKept i = ⟨⟨k, z⟩, hmem_all⟩ := Equiv.symm_apply_apply _ _
          have hpi : p i = center k z := by simp only [p, heqi]
          have hUi : U i = U_face k := by simp only [U, heqi]
          apply hxΩ.2
          refine Set.mem_iUnion.mpr ⟨i, ?_⟩
          rw [hpi, hUi]
          exact hx_in_cube
        have hnot_pred : ¬keptPred k z := fun hp => hz_not_kept ((hmem_kept k z).mpr hp)
        have hex_l : ∃ l, l ≠ k ∧ R * a l - (2 * σ + 2) < inner ℝ (center k z) (ν l) := by
          by_contra hall
          push Not at hall
          exact hnot_pred ⟨hz0, hall⟩
        obtain ⟨l, hlk, hcl⟩ := hex_l
        have hdist : ‖x - center k z‖ < σ := norm_sub_lt_of_mem_cubeAt hd hS hx_in_cube
        have hxl_gt : R * a l - (3 * σ + 2) < inner ℝ x (ν l) := by
          have hdiff : inner ℝ (center k z) (ν l) - inner ℝ x (ν l) ≤ ‖x - center k z‖ := by
            rw [← inner_sub_left]
            calc inner ℝ (center k z - x) (ν l)
                ≤ |inner ℝ (center k z - x) (ν l)| := le_abs_self _
              _ ≤ ‖center k z - x‖ * ‖ν l‖ := abs_real_inner_le_norm _ _
              _ = ‖x - center k z‖ := by rw [hν l, mul_one, norm_sub_rev]
          linarith
        have hne1 : ν k ≠ ν l := fun h => hlk (hinj h).symm
        have hne2 : ν k ≠ -ν l := by
          intro hneg
          have hinner_neg : inner ℝ x (ν l) = -inner ℝ x (ν k) := by
            have : ν l = -ν k := by rw [hneg, neg_neg]
            rw [this, inner_neg_right]
          have hRa_k := hRa_ge k
          have hRa_l := hRa_ge l
          linarith
        have hkl_mem : (k, l) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1, hne2⟩
        apply hxB
        refine Set.mem_iUnion₂.mpr ⟨(k, l), hkl_mem, hx_norm, ?_, ?_⟩
        · exact abs_le.mpr ⟨by linarith, by linarith [hx_dil k]⟩
        · exact abs_le.mpr ⟨by linarith, by linarith [hx_dil l]⟩
    have hB_int : Integrable (B.indicator (fun _ => M_f)) volume :=
      (integrable_indicator_iff hB_meas).mpr
        ((continuousOn_const.integrableOn_compact (isCompact_closedBall 0 (R * ρ₀))).mono_set
          (Set.iUnion₂_subset fun kl _ => hS_sub_ball kl))
    have hint_le : ∫ x in Ω_rem, f x ≤ M_f * volume.real B := by
      calc ∫ x in Ω_rem, f x
          ≤ ∫ x in Ω_rem, B.indicator (fun _ => M_f) x :=
            integral_mono_ae hf_int hB_int.integrableOn h_ae
        _ ≤ ∫ x, B.indicator (fun _ => M_f) x :=
            setIntegral_le_integral hB_int
              (Filter.Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => hMf_pos.le) x)
        _ = M_f * volume.real B := by
            rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm]
    have hvolB_le : volume.real B ≤ (∑ kl ∈ pairs, C₂ kl * ρ₀ ^ (d - 2)) * R ^ (d - 2) := by
      have hsum_ne_top : ∑ kl ∈ pairs, volume (S_kl kl) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun kl _ => hS_ne_top kl
      have h1 : volume.real B ≤ ∑ kl ∈ pairs, volume.real (S_kl kl) := by
        rw [Measure.real_def]
        have hle := ENNReal.toReal_mono hsum_ne_top (measure_biUnion_finset_le pairs S_kl)
        rw [ENNReal.toReal_sum fun kl _ => hS_ne_top kl] at hle
        simpa only [Measure.real_def] using hle
      calc volume.real B
          ≤ ∑ kl ∈ pairs, volume.real (S_kl kl) := h1
        _ ≤ ∑ kl ∈ pairs, C₂ kl * (R * ρ₀) ^ (d - 2) :=
            Finset.sum_le_sum fun kl hkl =>
              hC₂_bd kl hkl (R * ρ₀) (by nlinarith) (R * a kl.1) (R * a kl.2)
        _ = (∑ kl ∈ pairs, C₂ kl * ρ₀ ^ (d - 2)) * R ^ (d - 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun kl _ => ?_
            rw [mul_pow]; ring
    calc ∫ x in Ω_rem, f x
        ≤ M_f * volume.real B := hint_le
      _ ≤ M_f * ((∑ kl ∈ pairs, C₂ kl * ρ₀ ^ (d - 2)) * R ^ (d - 2)) :=
          mul_le_mul_of_nonneg_left hvolB_le hMf_pos.le
      _ = C_rem * R ^ (d - 2) := by simp only [C_rem]; ring
      _ ≤ C * R ^ (d - 2) := mul_le_mul_of_nonneg_right hCrem_le (by positivity)
  -- Conjunct 9: total cube count upper bound
  have h9_cnt : (n : ℝ) ≤ C * R ^ (d - 1) := by
    have h2S_ge : (1 : ℝ) ≤ (2 * S) ^ (d - 1) := one_le_pow₀ (by linarith)
    have hNk_le : ∀ k, (N k : ℝ) ≤ C₁ k * (R * ρ₀) ^ (d - 1) := fun k => by
      have hface_sub : faceLayer ν a R k ⊆ {x : E d | ‖x‖ ≤ R * ρ₀ ∧ |inner ℝ x (ν k) - R * a k| ≤ 1} := by
        intro x ⟨hxlo, hxhi, hxl⟩
        refine ⟨norm_le_of_mem_dilate hR_pos hpoly_norm ((mem_dilate_poly hR_pos x).mpr fun l => ?_),
          abs_le.mpr ⟨by linarith, by linarith⟩⟩
        by_cases hlk : l = k
        · subst hlk; exact hxhi
        · linarith [hxl l hlk]
      have hslab_ne_top : volume {x : E d | ‖x‖ ≤ R * ρ₀ ∧ |inner ℝ x (ν k) - R * a k| ≤ 1} ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono fun x hx => mem_closedBall_zero_iff.mpr hx.1)
          (isCompact_closedBall 0 (R * ρ₀)).measure_lt_top)
      calc (N k : ℝ)
          = (N k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N k : ℝ) * (2 * S) ^ (d - 1) := mul_le_mul_of_nonneg_left h2S_ge (Nat.cast_nonneg _)
        _ ≤ volume.real (faceLayer ν a R k) := h7_count k
        _ ≤ volume.real {x : E d | ‖x‖ ≤ R * ρ₀ ∧ |inner ℝ x (ν k) - R * a k| ≤ 1} := by
            rw [Measure.real_def, Measure.real_def]
            exact ENNReal.toReal_mono hslab_ne_top (measure_mono hface_sub)
        _ ≤ C₁ k * (R * ρ₀) ^ (d - 1) := hC₁_bd k (R * ρ₀) (by nlinarith) (R * a k)
    calc (n : ℝ)
        = ∑ k : Fin m, (N k : ℝ) := by rw [h1_card]; push_cast; rfl
      _ ≤ ∑ k : Fin m, C₁ k * (R * ρ₀) ^ (d - 1) := Finset.sum_le_sum fun k _ => hNk_le k
      _ = C_cnt * R ^ (d - 1) := by
          simp only [C_cnt, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_pow]; ring
      _ ≤ C * R ^ (d - 1) := mul_le_mul_of_nonneg_right hCcnt_le (by positivity)
  exact ⟨N, n, p, U, h1_card, h2_disj, h3_half, h4_wall, h5_zero, h6_near, h7_count, h8_int, h9_cnt⟩

end OptimalBalls

end
