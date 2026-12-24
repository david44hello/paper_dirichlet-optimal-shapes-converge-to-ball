-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Glue
public import OptimalBalls.PolyCubes
public import OptimalBalls.Scaling

/-! # Lemma 3.1 of the paper: sets made of cells along the faces of a polytope -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

private lemma contDiff_inner_const (v : E d) : ContDiff ℝ ∞ (fun x : E d => inner ℝ x v) := by
  let L : E d →ₗ[ℝ] ℝ :=
    { toFun := fun x => inner ℝ x v
      map_add' := fun x y => inner_add_left x y v
      map_smul' := fun r x => by
        rw [real_inner_smul_left]
        simp }
  exact L.toContinuousLinearMap.contDiff

private lemma isOpen_poly {m : ℕ} (ν : Fin m → E d) (a : Fin m → ℝ) : IsOpen (poly ν a) := by
  have h : poly ν a = ⋂ k : Fin m, {x : E d | inner ℝ x (ν k) < a k} := by
    ext x
    simp [poly]
  rw [h]
  exact isOpen_iInter_of_finite fun k => isOpen_lt (contDiff_inner_const (ν k)).continuous continuous_const

private lemma isBounded_dilate {R : ℝ} (hR : 0 < R) {A : Set (E d)} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (dilate R A) := by
  rcases hA.subset_closedBall (0 : E d) with ⟨r, hr⟩
  have hsub : dilate R A ⊆ Metric.closedBall (0 : E d) (R * r) := by
    intro x hx
    have h1 : R⁻¹ • x ∈ Metric.closedBall (0 : E d) r := hr hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)] at h1
    calc ‖x‖
      _ = R * (R⁻¹ * ‖x‖) := by rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
      _ ≤ R * r := mul_le_mul_of_nonneg_left h1 hR.le
  exact Metric.isBounded_closedBall.subset hsub

private lemma contDiff_finset_prod {ι : Type*} (s : Finset ι) (f : ι → E d → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : E d => (1 : ℝ)))
  | @insert a s ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x
      exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_polyWall {m : ℕ} (ν : Fin m → E d) (a : Fin m → ℝ) (R : ℝ) :
    ContDiff ℝ ∞ (polyWall ν a R) :=
  contDiff_finset_prod Finset.univ (fun k x => wall (inner ℝ x (ν k) - R * a k)) fun k _ =>
    contDiff_wall.comp ((contDiff_inner_const (ν k)).sub contDiff_const)

private lemma polyWall_nonneg {m : ℕ} (ν : Fin m → E d) (a : Fin m → ℝ) (R : ℝ) (x : E d) :
    0 ≤ polyWall ν a R x :=
  Finset.prod_nonneg fun k _ => wall_nonneg _

private lemma polyWall_le_one {m : ℕ} (ν : Fin m → E d) (a : Fin m → ℝ) (R : ℝ) (x : E d) :
    polyWall ν a R x ≤ 1 := by
  unfold polyWall
  have h : ∀ s : Finset (Fin m), ∏ k ∈ s, wall (inner ℝ x (ν k) - R * a k) ≤ 1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk]
      have hs : 0 ≤ ∏ j ∈ s, wall (inner ℝ x (ν j) - R * a j) :=
        Finset.prod_nonneg fun j _ => wall_nonneg _
      calc wall (inner ℝ x (ν k) - R * a k) * ∏ j ∈ s, wall (inner ℝ x (ν j) - R * a j)
        _ ≤ 1 * ∏ j ∈ s, wall (inner ℝ x (ν j) - R * a j) :=
            mul_le_mul_of_nonneg_right (wall_le_one _) hs
        _ = ∏ j ∈ s, wall (inner ℝ x (ν j) - R * a j) := one_mul _
        _ ≤ 1 := ih
  exact h Finset.univ

private lemma tsupport_polyWall_subset {m : ℕ} (ν : Fin m → E d) (a : Fin m → ℝ) {R : ℝ} (hR : 0 < R) :
    tsupport (polyWall ν a R) ⊆ dilate R (poly ν a) := by
  let K : Set (E d) := ⋂ k : Fin m, {x : E d | inner ℝ x (ν k) ≤ R * a k - 1 / 2}
  have hK_closed : IsClosed K :=
    isClosed_iInter fun k => isClosed_le (contDiff_inner_const (ν k)).continuous continuous_const
  have hsupp : Function.support (polyWall ν a R) ⊆ K := by
    intro x hx
    rw [Function.mem_support] at hx
    refine mem_iInter.mpr fun k => ?_
    change inner ℝ x (ν k) ≤ R * a k - 1 / 2
    by_contra hlt
    have hge : -(1 / 2 : ℝ) ≤ inner ℝ x (ν k) - R * a k := by
      have : R * a k - 1 / 2 < inner ℝ x (ν k) := not_le.mp hlt
      linarith
    have hzero : polyWall ν a R x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (wall_eq_zero hge)
    exact hx hzero
  have htsupp : tsupport (polyWall ν a R) ⊆ K := closure_minimal hsupp hK_closed
  refine htsupp.trans fun x hx => ?_
  intro k
  have hk : inner ℝ x (ν k) ≤ R * a k - 1 / 2 := mem_iInter.mp hx k
  change inner ℝ (R⁻¹ • x) (ν k) < a k
  rw [real_inner_smul_left]
  calc R⁻¹ * inner ℝ x (ν k)
    _ < R⁻¹ * (R * a k) := mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hR)
    _ = a k := by rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]

private lemma abs_det_linearIsometryEquiv (U : E d ≃ₗᵢ[ℝ] E d) :
    |LinearMap.det U.toLinearMap| = 1 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b.toBasis b.toBasis U.toLinearMap
  have hrep : ∀ i : Fin d, ∑ k : Fin d, M k i • b k = U (b i) := by
    intro i
    simpa [M, LinearMap.toMatrix_apply] using b.toBasis.sum_repr (U (b i))
  have horth : ∀ k l : Fin d, inner ℝ (b k) (b l) = if k = l then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hmul : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : inner ℝ (U (b i)) (U (b j)) = inner ℝ (b i) (b j) := U.inner_map_map (b i) (b j)
    rw [horth i j] at h1
    rw [← h1, ← hrep i, ← hrep j, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    have h2 : ∑ l : Fin d, inner ℝ (M k i • b k) (M l j • b l)
        = ∑ l : Fin d, if k = l then M k i * M l j else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right, horth k l]
      split_ifs <;> ring
    rw [h2, Finset.sum_ite_eq]
    simp [Matrix.transpose_apply]
  have hdet : M.det * M.det = 1 := by
    have := congr_arg Matrix.det hmul
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using this
  have hsq : |M.det| ^ 2 = 1 := by
    rw [sq_abs]
    simpa [sq] using hdet
  have hMdet : |M.det| = 1 := by nlinarith [abs_nonneg M.det]
  simpa [M, LinearMap.det_toMatrix] using hMdet

private lemma volume_cubeAt (x : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) :
    volume (cubeAt x U r) = volume (cube d r) := by
  have hset : cubeAt x U r = translate (U.toLinearMap '' cube d r) x := by
    ext y
    constructor
    · intro hy
      exact ⟨U.symm (y - x), hy, by simp⟩
    · rintro ⟨z, hz, hzy⟩
      change U.symm (y - x) ∈ cube d r
      have hz' : U z = y - x := hzy
      rw [← hz']
      simpa using hz
  rw [hset, volume_translate, Measure.addHaar_image_linearMap, abs_det_linearIsometryEquiv U]
  simp

private lemma cube_subset_closedBall (hd : 1 ≤ d) {S : ℝ} (hS : 0 ≤ S) :
    cube d S ⊆ Metric.closedBall (0 : E d) ((d : ℝ) * S) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖x‖ = Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2) := EuclideanSpace.norm_eq x
  rw [hnorm]
  have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ((d : ℝ) * S) ^ 2 := by
    have h1 : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, S ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (x i), hx i]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hd_le : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    calc ∑ i : Fin d, ‖x i‖ ^ 2
      _ ≤ ∑ _i : Fin d, S ^ 2 := h1
      _ = (d : ℝ) * S ^ 2 := by simp
      _ ≤ (d : ℝ) ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_right hd_le (sq_nonneg S)
      _ = ((d : ℝ) * S) ^ 2 := by ring
  calc Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2)
    _ ≤ Real.sqrt (((d : ℝ) * S) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (d : ℝ) * S := Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg d) hS)

theorem recovery [NeZero d] (hd : 2 ≤ d) (c : Cell d) {m : ℕ} {ν : Fin m → E d} {a : Fin m → ℝ}
    (hν : ∀ k, ‖ν k‖ = 1) (hinj : Function.Injective ν) (ha : ∀ k, 0 < a k)
    (hbdd : Bornology.IsBounded (poly ν a)) :
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∃ (Ω : Set (E d)) (N : Fin m → ℕ),
      IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
      volume.real (symmDiff Ω (dilate R (poly ν a))) ≤ C * R ^ (d - 1) ∧
      (∀ x, (∀ k, inner ℝ x (ν k) < R * a k - C) → x ∈ Ω) ∧
      (∀ k, N k * (2 * c.S) ^ (d - 1) ≤ volume.real (faceLayer ν a R k)) ∧
      (∀ θ ∈ Ioc (0 : ℝ) 1, ∃ T K : ℝ, Achieves Ω T K ∧
        seaEnergy d θ * volume.real Ω - (θ * T - K)
          ≤ ((∑ k, N k : ℕ) : ℝ) * (c.sea θ + c.states θ) + C * R ^ (d - 2) ∧
        |T - seaDensity d θ * volume.real Ω| ≤ C * R ^ (d - 1)) ∧
      (∀ τ ∈ Ioc (0 : ℝ) 2, ∃ T K : ℝ, Achieves Ω T K ∧
        |T - seaDensity d τ * volume.real Ω| ≤ C * R ^ (d - 1) ∧
        |K - seaKinetic d τ * volume.real Ω| ≤ C * R ^ (d - 1)) := by
  rcases poly_cubes hd c.one_le hν hinj ha hbdd with ⟨C₁, R₀, hC₁, hR₀, hpoly⟩
  rcases glue c with ⟨B, hB, hglue⟩
  have hd1 : 1 ≤ d := by omega
  have hS0 : 0 ≤ c.S := by linarith [c.one_le]
  have hcube_fin : volume (cube d c.S) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (cube_subset_closedBall hd1 hS0))
      (isCompact_closedBall (0 : E d) ((d : ℝ) * c.S)).measure_lt_top)
  let V : ℝ := volume.real (cube d c.S)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let C : ℝ := C₁ * (1 + V + 2 * B)
  have hC : 0 < C := by
    have : 0 < 1 + V + 2 * B := by linarith
    exact mul_pos hC₁ this
  refine ⟨C, R₀, hC, hR₀, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  rcases hpoly R hR with
    ⟨N, n, p, U, hn_eq, hpw, hP_half, hΨ_wall, h0_out, hcube_near, hN_le, hint_le, hn_le⟩
  let P : Set (E d) := dilate R (poly ν a)
  have hP_open : IsOpen P := isOpen_dilate hRpos (isOpen_poly ν a)
  have hP_bdd : Bornology.IsBounded P := isBounded_dilate hRpos hbdd
  have h0P : (0 : E d) ∈ P := by
    intro k
    change inner ℝ (R⁻¹ • (0 : E d)) (ν k) < a k
    simp [ha k]
  rcases hglue n p U P (polyWall ν a R) hP_open hP_bdd (contDiff_polyWall ν a R)
      (polyWall_nonneg ν a R) (polyWall_le_one ν a R) (tsupport_polyWall_subset ν a hRpos)
      hpw hP_half hΨ_wall ⟨0, h0P, h0_out⟩ with
    ⟨Ω, hΩ_open, hΩ_ne, hΩ_bdd, hΩ_eq, hθ_all, hτ_all⟩
  have hpow_le : R ^ (d - 2) ≤ R ^ (d - 1) := by
    have hdeq : d - 1 = (d - 2) + 1 := by omega
    rw [hdeq, pow_succ]
    nlinarith [pow_nonneg hRpos.le (d - 2)]
  have hBI_le : B * ∫ x in P \ ⋃ i, cubeAt (p i) (U i) c.S,
      (gradSq (polyWall ν a R) x + (1 - polyWall ν a R x ^ 2)) ≤ C * R ^ (d - 2) := by
    have hBC : B * C₁ ≤ C := by dsimp [C]; nlinarith
    calc B * ∫ x in P \ ⋃ i, cubeAt (p i) (U i) c.S,
          (gradSq (polyWall ν a R) x + (1 - polyWall ν a R x ^ 2))
      _ ≤ B * (C₁ * R ^ (d - 2)) := mul_le_mul_of_nonneg_left hint_le hB.le
      _ = (B * C₁) * R ^ (d - 2) := by ring
      _ ≤ C * R ^ (d - 2) := mul_le_mul_of_nonneg_right hBC (pow_nonneg hRpos.le (d - 2))
  have hBnI_le : B * ((n : ℝ) + ∫ x in P \ ⋃ i, cubeAt (p i) (U i) c.S,
      (gradSq (polyWall ν a R) x + (1 - polyWall ν a R x ^ 2))) ≤ C * R ^ (d - 1) := by
    have h2BC : 2 * B * C₁ ≤ C := by dsimp [C]; nlinarith
    have hsum : (n : ℝ) + ∫ x in P \ ⋃ i, cubeAt (p i) (U i) c.S,
        (gradSq (polyWall ν a R) x + (1 - polyWall ν a R x ^ 2))
        ≤ (2 * C₁) * R ^ (d - 1) := by
      have hI' : ∫ x in P \ ⋃ i, cubeAt (p i) (U i) c.S,
          (gradSq (polyWall ν a R) x + (1 - polyWall ν a R x ^ 2))
          ≤ C₁ * R ^ (d - 1) :=
        hint_le.trans (mul_le_mul_of_nonneg_left hpow_le hC₁.le)
      linarith
    calc B * ((n : ℝ) + ∫ x in P \ ⋃ i, cubeAt (p i) (U i) c.S,
          (gradSq (polyWall ν a R) x + (1 - polyWall ν a R x ^ 2)))
      _ ≤ B * ((2 * C₁) * R ^ (d - 1)) := mul_le_mul_of_nonneg_left hsum hB.le
      _ = (2 * B * C₁) * R ^ (d - 1) := by ring
      _ ≤ C * R ^ (d - 1) := mul_le_mul_of_nonneg_right h2BC (pow_nonneg hRpos.le (d - 1))
  refine ⟨Ω, N, hΩ_open, hΩ_ne, hΩ_bdd, ?_, ?_, hN_le, ?_, ?_⟩
  · have hsub : symmDiff Ω P ⊆ ⋃ i : Fin n, cubeAt (p i) (U i) c.S := by
      intro x hx
      by_contra hnot
      simp only [mem_iUnion, not_exists] at hnot
      have hiff := hΩ_eq x hnot
      rcases mem_symmDiff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hiff.mp h1)
      · exact h2 (hiff.mpr h1)
    have hle_enn : volume (symmDiff Ω P) ≤ (n : ℝ≥0∞) * volume (cube d c.S) := by
      calc volume (symmDiff Ω P)
        _ ≤ volume (⋃ i : Fin n, cubeAt (p i) (U i) c.S) := measure_mono hsub
        _ ≤ ∑ i : Fin n, volume (cubeAt (p i) (U i) c.S) := measure_iUnion_fintype_le _ _
        _ = ∑ _i : Fin n, volume (cube d c.S) :=
            Finset.sum_congr rfl fun i _ => volume_cubeAt (p i) (U i) c.S
        _ = (n : ℝ≥0∞) * volume (cube d c.S) := by simp
    have hne_top : (n : ℝ≥0∞) * volume (cube d c.S) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hcube_fin
    have hvol_le : volume.real (symmDiff Ω P) ≤ (n : ℝ) * V := by
      calc volume.real (symmDiff Ω P)
        _ = (volume (symmDiff Ω P)).toReal := rfl
        _ ≤ ((n : ℝ≥0∞) * volume (cube d c.S)).toReal := ENNReal.toReal_mono hne_top hle_enn
        _ = (n : ℝ) * V := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
            rfl
    have hCV : C₁ * V ≤ C := by dsimp [C]; nlinarith
    calc volume.real (symmDiff Ω P)
      _ ≤ (n : ℝ) * V := hvol_le
      _ ≤ (C₁ * R ^ (d - 1)) * V := mul_le_mul_of_nonneg_right hn_le hV
      _ = (C₁ * V) * R ^ (d - 1) := by ring
      _ ≤ C * R ^ (d - 1) := mul_le_mul_of_nonneg_right hCV (pow_nonneg hRpos.le (d - 1))
  · intro x hx
    have hC₁C : C₁ ≤ C := by dsimp [C]; nlinarith
    have hx_not_cube : ∀ i, x ∉ cubeAt (p i) (U i) c.S := by
      intro i hxi
      rcases hcube_near i x hxi with ⟨k, hk⟩
      have hxk := hx k
      linarith
    have hxP : x ∈ P := by
      intro k
      change inner ℝ (R⁻¹ • x) (ν k) < a k
      rw [real_inner_smul_left]
      have hxk : inner ℝ x (ν k) < R * a k := by linarith [hx k]
      calc R⁻¹ * inner ℝ x (ν k)
        _ < R⁻¹ * (R * a k) := mul_lt_mul_of_pos_left hxk (inv_pos.mpr hRpos)
        _ = a k := by rw [← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul]
    exact (hΩ_eq x hx_not_cube).mpr hxP
  · intro θ hθ
    rcases hθ_all θ hθ with ⟨T, K, hach, h1, h2⟩
    refine ⟨T, K, hach, ?_, h2.trans hBnI_le⟩
    rw [← hn_eq]
    linarith [h1, hBI_le]
  · intro τ hτ
    rcases hτ_all τ hτ with ⟨T, K, hach, h1, h2⟩
    exact ⟨T, K, hach, h1.trans hBnI_le, h2.trans hBnI_le⟩

/-- The energy of the sets of `recovery`. -/
theorem excess_le_of_achieves {γ : ℝ} (hd : 1 ≤ d) (hγ : 1 ≤ γ) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hvol : volume Ω ≠ ⊤) {e : ℝ → ℝ} (he : Integrable e (rieszMeasure γ))
    (h : ∀ θ ∈ Ioc (0 : ℝ) 1, ∃ T K : ℝ, Achieves Ω T K ∧ seaEnergy d θ * volume.real Ω - (θ * T - K) ≤ e θ) :
    excess γ Ω ≤ ∫ θ, e θ ∂(rieszMeasure γ) := by
  obtain ⟨hint, heq⟩ := excess_eq hd hγ hΩ hne hvol
  rw [heq]
  refine integral_mono_ae hint he ?_
  filter_upwards [rieszMeasure_ae γ] with θ hθ
  rcases h θ hθ with ⟨T, K, hach, hle⟩
  have h1 : θ * T - K ≤ rieszMean 1 Ω θ := hach θ
  linarith

end OptimalBalls

end
