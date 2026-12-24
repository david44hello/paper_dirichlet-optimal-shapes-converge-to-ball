-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.RieszMean

/-! # Dilations and translations -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- Transport of the competitors of the min-max principle under a smooth change of variables `g`. -/
private theorem evt {g g' : E d → E d} (hl : ∀ x, g' (g x) = x) (hr : ∀ x, g (g' x) = x)
    (hg : ContDiff ℝ ∞ g) (hg' : Continuous g') {a b : ℝ} (ha : 0 ≤ a)
    (hm : ∀ u : E d → ℂ, mass (fun x => u (g x)) = a * mass u)
    (he : ∀ u : E d → ℂ, energy (fun x => u (g x)) = a * (b * energy u)) (hb : 0 ≤ b)
    {A B : Set (E d)} (hAB : ∀ x, g x ∈ A → x ∈ B) {k : ℕ} {m : ℝ}
    (h : ∃ V : Submodule ℂ (E d → ℂ), V ≤ testFunctions A ∧ Module.finrank ℂ V = k + 1 ∧
      ∀ u ∈ V, energy u ≤ m * mass u) :
    ∃ V : Submodule ℂ (E d → ℂ), V ≤ testFunctions B ∧ Module.finrank ℂ V = k + 1 ∧
      ∀ u ∈ V, energy u ≤ (b * m) * mass u := by
  obtain ⟨V, hV, hf, hq⟩ := h
  let e : E d ≃ₜ E d :=
    { toFun := g, invFun := g', left_inv := hl, right_inv := hr,
      continuous_toFun := hg.continuous, continuous_invFun := hg' }
  let L : (E d → ℂ) ≃ₗ[ℂ] (E d → ℂ) :=
    { toFun := fun u x => u (g x)
      invFun := fun u x => u (g' x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun u => funext fun x => congrArg u (hr x)
      right_inv := fun u => funext fun x => congrArg u (hl x) }
  refine ⟨V.map (L : (E d → ℂ) →ₗ[ℂ] (E d → ℂ)), ?_, (LinearEquiv.finrank_map_eq L V).trans hf, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hv
    obtain ⟨h1, h2, h3⟩ := hV hu
    have c1 : ContDiff ℝ ∞ (u ∘ g) := h1.comp hg
    have c2 : HasCompactSupport (u ∘ g) := h2.comp_homeomorph e
    have c3 : tsupport (u ∘ g) ⊆ B := fun x hx =>
      hAB x (h3 (tsupport_comp_subset_preimage u hg.continuous hx))
    exact ⟨c1, c2, c3⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hv
    change energy (fun x => u (g x)) ≤ (b * m) * mass (fun x => u (g x))
    rw [hm u, he u]
    calc a * (b * energy u) ≤ a * (b * (m * mass u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hq u hu) hb) ha
      _ = (b * m) * (a * mass u) := by ring

theorem volume_dilate {R : ℝ} (hR : 0 < R) (A : Set (E d)) :
    volume (dilate R A) = ENNReal.ofReal (R ^ d) * volume A := by
  have h := Measure.addHaar_preimage_smul (volume : Measure (E d)) (inv_ne_zero hR.ne') A
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hR d)] at h
  exact h

theorem isOpen_dilate {R : ℝ} (hR : 0 < R) {A : Set (E d)} (hA : IsOpen A) : IsOpen (dilate R A) := by
  have _ := hR
  exact hA.preimage (continuous_const_smul R⁻¹)

theorem dilate_dilate {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (A : Set (E d)) :
    dilate R (dilate R' A) = dilate (R * R') A := by
  have _ := hR
  have _ := hR'
  ext x
  change R'⁻¹ • R⁻¹ • x ∈ A ↔ (R * R')⁻¹ • x ∈ A
  rw [smul_smul, mul_inv_rev]

private theorem mass_dil {R : ℝ} (hR : 0 < R) (u : E d → ℂ) :
    mass (fun x => u (R⁻¹ • x)) = R ^ d * mass u := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E d))
    (fun x => ‖u x‖ ^ 2) hR.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
  exact h

private theorem gradSq_dil (R : ℝ) (u : E d → ℂ) (x : E d) :
    gradSq (fun x => u (R⁻¹ • x)) x = R⁻¹ ^ 2 * gradSq u (R⁻¹ • x) := by
  have h : fderiv ℝ (fun x => u (R⁻¹ • x)) x = R⁻¹ • fderiv ℝ u (R⁻¹ • x) := fderiv_comp_smul R⁻¹
  unfold gradSq pd
  rw [Finset.mul_sum, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (R⁻¹ • fderiv ℝ u (R⁻¹ • x)) (EuclideanSpace.single i 1)
      = R⁻¹ • fderiv ℝ u (R⁻¹ • x) (EuclideanSpace.single i 1) := by
    first
      | rfl
      | exact smul_apply _ _ _
      | simp
  rw [h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem energy_dil {R : ℝ} (hR : 0 < R) (u : E d → ℂ) :
    energy (fun x => u (R⁻¹ • x)) = R ^ d * (R⁻¹ ^ 2 * energy u) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E d))
    (fun x => gradSq u x) hR.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
  have hh : ∀ x : E d, gradSq (fun x => u (R⁻¹ • x)) x = R⁻¹ ^ 2 * gradSq u (R⁻¹ • x) :=
    gradSq_dil R u
  unfold energy
  simp only [hh]
  rw [integral_const_mul, h]
  ring

private theorem dil_mem {R : ℝ} (hR : 0 < R) {A B : Set (E d)}
    (hAB : ∀ x : E d, R⁻¹ • x ∈ A → x ∈ B) {k : ℕ} {m : ℝ}
    (h : ∃ V : Submodule ℂ (E d → ℂ), V ≤ testFunctions A ∧ Module.finrank ℂ V = k + 1 ∧
      ∀ u ∈ V, energy u ≤ m * mass u) :
    ∃ V : Submodule ℂ (E d → ℂ), V ≤ testFunctions B ∧ Module.finrank ℂ V = k + 1 ∧
      ∀ u ∈ V, energy u ≤ (R⁻¹ ^ 2 * m) * mass u :=
  evt (g := fun x => R⁻¹ • x) (g' := fun x => R • x)
    (fun x => smul_inv_smul₀ hR.ne' x) (fun x => inv_smul_smul₀ hR.ne' x)
    (contDiff_id.const_smul R⁻¹) (continuous_const_smul R)
    (pow_nonneg hR.le d) (mass_dil hR) (energy_dil hR) (sq_nonneg _) hAB h

open scoped Pointwise in
private theorem eig_dil {R : ℝ} (hR : 0 < R) (A : Set (E d)) (k : ℕ) :
    dirichletEigenvalue (dilate R A) k = R⁻¹ ^ 2 * dirichletEigenvalue A k := by
  unfold dirichletEigenvalue
  refine Eq.trans ?_ ((Real.sInf_smul_of_nonneg (sq_nonneg R⁻¹) _).trans (smul_eq_mul _ _))
  congr 1
  ext m
  rw [Set.mem_smul_set]
  constructor
  · intro h
    refine ⟨R⁻¹⁻¹ ^ 2 * m, dil_mem (inv_pos.2 hR) (B := A) (fun x hx => ?_) h, ?_⟩
    · have hx' : R⁻¹ • R⁻¹⁻¹ • x ∈ A := hx
      rwa [smul_inv_smul₀ (inv_ne_zero hR.ne')] at hx'
    · rw [smul_eq_mul, inv_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hR.ne', one_pow, one_mul]
  · rintro ⟨m', h, rfl⟩
    exact dil_mem hR (fun x hx => hx) h

theorem eigenvalue_dilate {R : ℝ} (hR : 0 < R) (A : Set (E d)) (k : ℕ) :
    dirichletEigenvalue (dilate R A) k = R⁻¹ ^ 2 * dirichletEigenvalue A k :=
  eig_dil hR A k

theorem rieszMean_scaling (γ : ℝ) {lam : ℝ} (hlam : 0 < lam) (A : Set (E d)) :
    rieszMean γ A lam = lam ^ γ * rieszMean γ (dilate (Real.sqrt lam) A) 1 := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hsq : (Real.sqrt lam)⁻¹ ^ 2 = lam⁻¹ := by rw [inv_pow, Real.sq_sqrt hlam.le]
  simp only [rieszMean_eq_tsum]
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h : max (lam - dirichletEigenvalue A k) 0
      = lam * max (1 - lam⁻¹ * dirichletEigenvalue A k) 0 := by
    rw [mul_max_of_nonneg _ _ hlam.le, mul_zero, mul_sub, mul_one, mul_inv_cancel_left₀ hlam.ne']
  rw [eigenvalue_dilate hs, hsq, h, Real.mul_rpow hlam.le (le_max_right _ _)]

theorem weylConst_nonneg (γ : ℝ) : 0 ≤ weylConst γ d := by
  unfold weylConst
  exact integral_nonneg fun ξ => Real.rpow_nonneg (le_max_right _ _) _

/-- Formula (2.4) of the paper. -/
theorem excess_scaling (γ : ℝ) {lam : ℝ} (hlam : 0 < lam) (A : Set (E d)) :
    rieszMean γ A lam - weylConst γ d * lam ^ (γ + d / 2) * volume.real A
      = -(lam ^ γ * excess γ (dilate (Real.sqrt lam) A)) := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hd : Real.sqrt lam ^ d = lam ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    congr 1
    ring
  have hv : volume.real (dilate (Real.sqrt lam) A) = Real.sqrt lam ^ d * volume.real A := by
    rw [measureReal_def, measureReal_def, volume_dilate hs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hs.le d)]
  unfold excess
  rw [rieszMean_scaling γ hlam A, hv, hd, Real.rpow_add hlam]
  ring

theorem volume_translate (A : Set (E d)) (y : E d) : volume (translate A y) = volume A := by
  have e : translate A y = (fun x => x + -y) ⁻¹' A := by
    ext x
    change x - y ∈ A ↔ x + -y ∈ A
    rw [sub_eq_add_neg]
  rw [e]
  exact measure_preimage_add_right volume (-y) A

private theorem mass_tr (y : E d) (u : E d → ℂ) : mass (fun x => u (x - y)) = 1 * mass u := by
  rw [one_mul]
  exact integral_sub_right_eq_self (fun x => ‖u x‖ ^ 2) y

private theorem energy_tr (y : E d) (u : E d → ℂ) :
    energy (fun x => u (x - y)) = 1 * (1 * energy u) := by
  have h : ∀ x : E d, gradSq (fun z => u (z - y)) x = gradSq u (x - y) := by
    intro x
    have h1 : fderiv ℝ (fun z => u (z - y)) x = fderiv ℝ u (x - y) := fderiv_comp_sub y
    unfold gradSq pd
    rw [h1]
  rw [one_mul, one_mul]
  unfold energy
  simp only [h]
  exact integral_sub_right_eq_self (fun x => gradSq u x) y

private theorem tr_mem (y : E d) {A B : Set (E d)}
    (hAB : ∀ x : E d, x - y ∈ A → x ∈ B) {k : ℕ} {m : ℝ}
    (h : ∃ V : Submodule ℂ (E d → ℂ), V ≤ testFunctions A ∧ Module.finrank ℂ V = k + 1 ∧
      ∀ u ∈ V, energy u ≤ m * mass u) :
    ∃ V : Submodule ℂ (E d → ℂ), V ≤ testFunctions B ∧ Module.finrank ℂ V = k + 1 ∧
      ∀ u ∈ V, energy u ≤ (1 * m) * mass u :=
  evt (g := fun x => x - y) (g' := fun x => x + y)
    (fun x => sub_add_cancel x y) (fun x => add_sub_cancel_right x y)
    (contDiff_id.sub contDiff_const) (continuous_id.add continuous_const)
    zero_le_one (mass_tr y) (energy_tr y) zero_le_one hAB h

theorem eigenvalue_translate (A : Set (E d)) (y : E d) (k : ℕ) :
    dirichletEigenvalue (translate A y) k = dirichletEigenvalue A k := by
  unfold dirichletEigenvalue
  congr 1
  ext m
  constructor
  · intro h
    have hAB : ∀ x : E d, x - -y ∈ translate A y → x ∈ A := by
      intro x hx
      have hx' : x - -y - y ∈ A := hx
      rwa [sub_neg_eq_add, add_sub_cancel_right] at hx'
    have h' := tr_mem (-y) hAB h
    rwa [one_mul] at h'
  · intro h
    have h' := tr_mem y (B := translate A y) (fun x hx => hx) h
    rwa [one_mul] at h'

theorem excess_translate (γ : ℝ) (A : Set (E d)) (y : E d) : excess γ (translate A y) = excess γ A := by
  unfold excess
  simp only [rieszMean_eq_tsum]
  simp only [measureReal_def, volume_translate, eigenvalue_translate]

end OptimalBalls

end
