-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Union
public import OptimalBalls.Perimeter

/-! # The upper bound: nearly optimal sets made of cells along a polytope close to the ball -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

private lemma mem_dilate_iff {R : ℝ} {A : Set (E d)} {x : E d} :
    x ∈ dilate R A ↔ R⁻¹ • x ∈ A := Iff.rfl

private lemma mem_poly_iff {m : ℕ} {ν : Fin m → E d} {a : Fin m → ℝ} {x : E d} :
    x ∈ poly ν a ↔ ∀ k, inner ℝ x (ν k) < a k := Iff.rfl

private lemma mem_translate_iff {A : Set (E d)} {y x : E d} :
    x ∈ translate A y ↔ x - y ∈ A := Iff.rfl

private lemma one_add_pow_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (n : ℕ) :
    (1 + η) ^ n ≤ 1 + (2 : ℝ) ^ n * η := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have h2 : (1 + η) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    calc (1 + η) ^ (n + 1)
        = (1 + η) ^ n + η * (1 + η) ^ n := by ring
      _ ≤ (1 + (2 : ℝ) ^ n * η) + η * (2 : ℝ) ^ n := by nlinarith
      _ = 1 + (2 : ℝ) ^ (n + 1) * η := by ring

private lemma pow_sub_pow_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    (b - a) * b ^ (n - 1) ≤ b ^ n - a ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hpow : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha hab k
  simp only [Nat.add_sub_cancel, pow_succ]
  nlinarith

private lemma pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    b ^ n - a ^ n ≤ (n : ℝ) * (b - a) * b ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hpow : b ^ (m + 1) - a ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * (b - a) * b ^ m := ih
      have hnonneg : 0 ≤ b ^ (m + 1) - a ^ (m + 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ ha hab (m + 1))
      have h1 : a * (b ^ (m + 1) - a ^ (m + 1)) ≤ b * (((m + 1 : ℕ) : ℝ) * (b - a) * b ^ m) :=
        mul_le_mul hab hpow hnonneg (by linarith)
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsub, hcast]
      calc b ^ (m + 1 + 1) - a ^ (m + 1 + 1)
          = (b - a) * b ^ (m + 1) + a * (b ^ (m + 1) - a ^ (m + 1)) := by ring
        _ ≤ (b - a) * b ^ (m + 1) + b * (((m + 1 : ℕ) : ℝ) * (b - a) * b ^ m) := by linarith
        _ = (((m + 1 : ℕ) : ℝ) + 1) * (b - a) * b ^ (m + 1) := by ring

private lemma abs_volume_real_sub_le {A B : Set (E d)} (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤) :
    |volume.real A - volume.real B| ≤ volume.real (symmDiff A B) := by
  have hle : ∀ {X Y : Set (E d)}, volume X ≠ ⊤ → volume Y ≠ ⊤ →
      volume.real X - volume.real Y ≤ volume.real (symmDiff X Y) := by
    intro X Y hX hY
    have hsub1 : X ⊆ Y ∪ symmDiff X Y := fun x hx => by
      by_cases h : x ∈ Y
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hx, h⟩)
    have hsub2 : symmDiff X Y ⊆ X ∪ Y := fun x hx =>
      hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hSD_ne : volume (symmDiff X Y) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt ((measure_mono hsub2).trans (measure_union_le X Y))
        (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hX, lt_top_iff_ne_top.mpr hY⟩))
    have h1 : volume X ≤ volume Y + volume (symmDiff X Y) :=
      (measure_mono hsub1).trans (measure_union_le Y (symmDiff X Y))
    have h2 : (volume X).toReal ≤ (volume Y + volume (symmDiff X Y)).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hY, hSD_ne⟩) h1
    rw [ENNReal.toReal_add hY hSD_ne] at h2
    change (volume X).toReal - (volume Y).toReal ≤ (volume (symmDiff X Y)).toReal
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hle hA hB, by rw [symmDiff_comm]; exact hle hB hA⟩

private lemma isBounded_volume_ne_top {A : Set (E d)} (hA : Bornology.IsBounded A) :
    volume A ≠ ⊤ := by
  obtain ⟨r, hr⟩ := hA.subset_closedBall (0 : E d)
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hr) measure_closedBall_lt_top)

private lemma exists_disjoint_translate [NeZero d] {A B : Set (E d)} (hA : Bornology.IsBounded A)
    (hB : Bornology.IsBounded B) : ∃ y : E d, Disjoint A (translate B y) := by
  obtain ⟨r₁, hr₁⟩ := hA.subset_closedBall (0 : E d)
  obtain ⟨r₂, hr₂⟩ := hB.subset_closedBall (0 : E d)
  let M : ℝ := max r₁ 0 + max r₂ 0 + 1
  have hM : 0 < M := by positivity
  let v : E d := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hv : v ≠ 0 := by
    intro h
    have h0 : v 0 = (0 : E d) 0 := congrArg (fun z : E d => z 0) h
    simp [v] at h0
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨(M / ‖v‖) • v, Set.disjoint_left.mpr fun x hxA hxB => ?_⟩
  have h1 : ‖x‖ ≤ max r₁ 0 := by
    have := Metric.mem_closedBall.mp (hr₁ hxA)
    rw [dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have h2 : ‖x - (M / ‖v‖) • v‖ ≤ max r₂ 0 := by
    have := Metric.mem_closedBall.mp (hr₂ (mem_translate_iff.mp hxB))
    rw [dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have h3 : ‖(M / ‖v‖) • v‖ = M := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne']
  have h4 : ‖(M / ‖v‖) • v‖ ≤ ‖x‖ + ‖x - (M / ‖v‖) • v‖ := by
    calc ‖(M / ‖v‖) • v‖
        = ‖x - (x - (M / ‖v‖) • v)‖ := by congr 1; abel
      _ ≤ ‖x‖ + ‖x - (M / ‖v‖) • v‖ := norm_sub_le x (x - (M / ‖v‖) • v)
  linarith

private lemma rpow_one_sub_inv_le {d : ℕ} (hd : 2 ≤ d) {C₄ R v : ℝ} (hC₄ : 0 < C₄) (hR : 1 ≤ R)
    (hv0 : 0 < v) (hv : v ≤ C₄ * R ^ (d - 1)) :
    (1 + v) ^ (1 - 1 / (d : ℝ)) ≤ (1 + C₄) * R ^ (d - 1) ∧
    (1 + v) ^ (1 - 1 / (d : ℝ)) ≤ (1 + C₄) * (R ^ (d - 1) / Real.sqrt R) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hR_pos : 0 < R := by linarith
  have hp_pos : 0 < 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) < 1 := by rw [div_lt_one hd_pos]; linarith
    linarith
  have hp_le1 : 1 - 1 / (d : ℝ) ≤ 1 := by
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  have h1v_le : 1 + v ≤ (1 + C₄) * R ^ (d - 1) := by
    have h1R : (1 : ℝ) ≤ R ^ (d - 1) := by simpa using pow_le_pow_left₀ zero_le_one hR (d - 1)
    linarith [show (1 + C₄) * R ^ (d - 1) = R ^ (d - 1) + C₄ * R ^ (d - 1) by ring]
  constructor
  · calc (1 + v) ^ (1 - 1 / (d : ℝ))
        ≤ (1 + v) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp_le1
      _ = 1 + v := Real.rpow_one _
      _ ≤ (1 + C₄) * R ^ (d - 1) := h1v_le
  · have h1 : (1 + v) ^ (1 - 1 / (d : ℝ)) ≤ ((1 + C₄) * R ^ (d - 1)) ^ (1 - 1 / (d : ℝ)) :=
      Real.rpow_le_rpow (by linarith) h1v_le hp_pos.le
    rw [Real.mul_rpow (by positivity) (by positivity)] at h1
    have h2 : (1 + C₄) ^ (1 - 1 / (d : ℝ)) ≤ 1 + C₄ := by
      calc (1 + C₄) ^ (1 - 1 / (d : ℝ)) ≤ (1 + C₄) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hp_le1
        _ = 1 + C₄ := Real.rpow_one _
    have hexp : ((d - 1 : ℕ) : ℝ) * (1 - 1 / (d : ℝ)) ≤ ((d - 1 : ℕ) : ℝ) - 1 / 2 := by
      have hdsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd1, Nat.cast_one]
      rw [hdsub]
      have hdiv : 1 / 2 ≤ ((d : ℝ) - 1) / (d : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hd_pos]
        linarith
      have heq : ((d : ℝ) - 1) * (1 - 1 / (d : ℝ)) = ((d : ℝ) - 1) - ((d : ℝ) - 1) / (d : ℝ) := by ring
      linarith
    have h3 : (R ^ (d - 1)) ^ (1 - 1 / (d : ℝ)) ≤ R ^ (d - 1) / Real.sqrt R := by
      calc (R ^ (d - 1)) ^ (1 - 1 / (d : ℝ))
          = (R ^ ((d - 1 : ℕ) : ℝ)) ^ (1 - 1 / (d : ℝ)) := by rw [Real.rpow_natCast]
        _ = R ^ (((d - 1 : ℕ) : ℝ) * (1 - 1 / (d : ℝ))) := by rw [← Real.rpow_mul hR_pos.le]
        _ ≤ R ^ (((d - 1 : ℕ) : ℝ) - 1 / 2) := Real.rpow_le_rpow_of_exponent_le hR hexp
        _ = R ^ ((d - 1 : ℕ) : ℝ) / R ^ (1 / 2 : ℝ) := Real.rpow_sub hR_pos _ _
        _ = R ^ (d - 1) / Real.sqrt R := by rw [Real.rpow_natCast, Real.sqrt_eq_rpow]
    calc (1 + v) ^ (1 - 1 / (d : ℝ))
        ≤ (1 + C₄) ^ (1 - 1 / (d : ℝ)) * (R ^ (d - 1)) ^ (1 - 1 / (d : ℝ)) := h1
      _ ≤ (1 + C₄) * (R ^ (d - 1) / Real.sqrt R) :=
          mul_le_mul h2 h3 (Real.rpow_nonneg (by positivity) _) (by positivity)

private lemma cellEnergy_one_eq [NeZero d] (c : Cell d) :
    c.sea 1 + c.states 1 = c.cellEnergy 1 := by
  have hμ : rieszMeasure 1 = Measure.dirac 1 := by simp [rieszMeasure]
  have hae : (fun θ => c.sea θ + c.states θ) =ᵐ[Measure.dirac (1 : ℝ)]
      (fun _ => c.sea 1 + c.states 1) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    have hsub : {θ : ℝ | ¬ (c.sea θ + c.states θ = c.sea 1 + c.states 1)} ⊆ ({(1 : ℝ)} : Set ℝ)ᶜ := by
      intro θ hθ h1
      exact hθ (by rw [Set.mem_singleton_iff.mp h1])
    refine measure_mono_null hsub ?_
    rw [Measure.dirac_apply' (1 : ℝ) (measurableSet_singleton (1 : ℝ)).compl]
    simp
  calc c.sea 1 + c.states 1
      = ∫ _ : ℝ, (c.sea 1 + c.states 1) ∂(Measure.dirac (1 : ℝ)) := by
          rw [integral_const, smul_eq_mul]
          change _ = (Measure.dirac (1 : ℝ) univ).toReal * _
          rw [Measure.dirac_apply' (1 : ℝ) MeasurableSet.univ]
          simp
    _ = ∫ θ, (c.sea θ + c.states θ) ∂(Measure.dirac (1 : ℝ)) := (integral_congr_ae hae).symm
    _ = c.cellEnergy 1 := by rw [← hμ]; rfl

private lemma poly_shell_volume {m : ℕ} {ν : Fin m → E d} {r R' : ℝ} (hr : 0 < r)
    (hR'_sub : 0 < R' - 1 / r) (hbddP : Bornology.IsBounded (poly ν (fun _ => r))) :
    {x : E d | ∀ k, inner ℝ x (ν k) < R' * r - 1} = dilate (R' - 1 / r) (poly ν (fun _ => r)) ∧
    volume.real (dilate R' (poly ν (fun _ => r)) \ dilate (R' - 1 / r) (poly ν (fun _ => r))) =
      volume.real (poly ν (fun _ => r)) * (R' ^ d - (R' - 1 / r) ^ d) := by
  let P : Set (E d) := poly ν (fun _ => r)
  have hR'_pos : 0 < R' := by linarith [one_div_pos.mpr hr]
  have hP_open : IsOpen P := by
    have heq : P = ⋂ k : Fin m, {x : E d | inner ℝ x (ν k) < r} := by
      ext x
      simp only [P, mem_poly_iff, mem_iInter]
      rfl
    rw [heq]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const) continuous_const
  have hP_vol_ne_top : volume P ≠ ⊤ := isBounded_volume_ne_top hbddP
  have hinner_set : {x : E d | ∀ k, inner ℝ x (ν k) < R' * r - 1} = dilate (R' - 1 / r) P := by
    have h1 : ∀ t : ℝ, (R' - 1 / r)⁻¹ * t < r ↔ t < R' * r - 1 := fun t => by
      have hmul : (R' - 1 / r) * r = R' * r - 1 := by
        rw [sub_mul, one_div_mul_cancel hr.ne']
      constructor <;> intro h
      · have hlt := mul_lt_mul_of_pos_left h hR'_sub
        rw [mul_inv_cancel_left₀ hR'_sub.ne', hmul] at hlt
        exact hlt
      · have hlt := mul_lt_mul_of_pos_left h (inv_pos.mpr hR'_sub)
        rwa [← hmul, inv_mul_cancel_left₀ hR'_sub.ne'] at hlt
    ext x
    rw [mem_dilate_iff, mem_poly_iff]
    change (∀ k, inner ℝ x (ν k) < R' * r - 1) ↔ (∀ k, inner ℝ ((R' - 1 / r)⁻¹ • x) (ν k) < r)
    simp only [real_inner_smul_left, h1]
  have hdil_sub : dilate (R' - 1 / r) P ⊆ dilate R' P := by
    intro x hx
    rw [← hinner_set] at hx
    have hx' : ∀ k, inner ℝ x (ν k) < R' * r - 1 := hx
    rw [mem_dilate_iff, mem_poly_iff]
    intro k
    rw [real_inner_smul_left]
    have hk : inner ℝ x (ν k) < R' * r := by linarith [hx' k]
    have hlt := mul_lt_mul_of_pos_left hk (inv_pos.mpr hR'_pos)
    rwa [inv_mul_cancel_left₀ hR'_pos.ne'] at hlt
  have hdil_vol : volume (dilate R' P) = ENNReal.ofReal (R' ^ d) * volume P := volume_dilate hR'_pos P
  have hdil_vol_ne_top : volume (dilate R' P) ≠ ⊤ := by
    rw [hdil_vol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_vol_ne_top
  have hdil2_open : IsOpen (dilate (R' - 1 / r) P) := isOpen_dilate hR'_sub hP_open
  have hdil2_vol : volume (dilate (R' - 1 / r) P) = ENNReal.ofReal ((R' - 1 / r) ^ d) * volume P :=
    volume_dilate hR'_sub P
  have hdil2_ne_top : volume (dilate (R' - 1 / r) P) ≠ ⊤ := by
    rw [hdil2_vol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_vol_ne_top
  refine ⟨hinner_set, ?_⟩
  change (volume (dilate R' P \ dilate (R' - 1 / r) P)).toReal = _
  rw [measure_diff hdil_sub hdil2_open.measurableSet.nullMeasurableSet hdil2_ne_top,
    ENNReal.toReal_sub_of_le (measure_mono hdil_sub) hdil_vol_ne_top,
    hdil_vol, hdil2_vol, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  change R' ^ d * volume.real P - (R' - 1 / r) ^ d * volume.real P = _
  ring

/-- Polytopes around the ball `B` that are close to it. -/
theorem ball_polytope (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) : ∃ (m : ℕ) (ν : Fin m → E d), (∀ k, ‖ν k‖ = 1) ∧
    Function.Injective ν ∧ Bornology.IsBounded (poly ν (fun _ => unitRadius d)) ∧
    unitBall d ⊆ poly ν (fun _ => unitRadius d) ∧
    volume.real (poly ν (fun _ => unitRadius d)) ≤ 1 + ε := by
  have hd1 : 1 ≤ d := by omega
  have hr : 0 < unitRadius d := unitRadius_pos hd1
  let η : ℝ := min 1 (ε / (2 : ℝ) ^ d)
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_pow : (1 + η) ^ d ≤ 1 + ε := by
    have h1 : (1 + η) ^ d ≤ 1 + (2 : ℝ) ^ d * η := one_add_pow_le hη_pos.le hη_le1 d
    have h2 : (2 : ℝ) ^ d * η ≤ ε := by
      calc (2 : ℝ) ^ d * η ≤ (2 : ℝ) ^ d * (ε / (2 : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    linarith
  let c : ℝ := 1 + η
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  have hcinv : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc1
  let S : Set (E d) := Metric.sphere (0 : E d) 1
  let U : S → Set (E d) := fun v => {u : E d | c⁻¹ < inner ℝ u v.1}
  have hUo : ∀ v : S, IsOpen (U v) := fun v =>
    isOpen_lt continuous_const (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const)
  have hUc : S ⊆ ⋃ v : S, U v := by
    intro u hu
    refine mem_iUnion.mpr ⟨⟨u, hu⟩, ?_⟩
    show c⁻¹ < inner ℝ u u
    rw [real_inner_self_eq_norm_sq]
    have hun : ‖u‖ = 1 := by
      have := Metric.mem_sphere.mp hu
      rwa [dist_zero_right] at this
    rw [hun, one_pow]
    exact hcinv
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : E d) (1 : ℝ)).elim_finite_subcover U hUo hUc
  let e : t ≃ Fin t.card := t.equivFin
  let ν : Fin t.card → E d := fun k => ((e.symm k).1 : E d)
  have hν : ∀ k, ‖ν k‖ = 1 := fun k => by
    have hmem : ν k ∈ Metric.sphere (0 : E d) 1 := (e.symm k).1.2
    have := Metric.mem_sphere.mp hmem
    rwa [dist_zero_right] at this
  have hinj : Function.Injective ν :=
    Subtype.val_injective.comp (Subtype.val_injective.comp e.symm.injective)
  have hsub_dil : poly ν (fun _ => unitRadius d) ⊆ dilate c (unitBall d) := by
    intro x hx
    rw [mem_dilate_iff]
    show c⁻¹ • x ∈ Metric.ball (0 : E d) (unitRadius d)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc0.le)]
    by_cases hx0 : x = 0
    · simp [hx0, hr]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : E d := ‖x‖⁻¹ • x
      have hu : u ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
      obtain ⟨v, hvt, huv⟩ := mem_iUnion₂.mp (ht hu)
      let k : Fin t.card := e ⟨v, hvt⟩
      have hνk : ν k = v.1 := by simp [ν, k]
      have hlt : c⁻¹ < inner ℝ u (ν k) := by rwa [hνk]
      have hinner : inner ℝ u (ν k) = ‖x‖⁻¹ * inner ℝ x (ν k) := real_inner_smul_left _ _ _
      have hxk : inner ℝ x (ν k) < unitRadius d := mem_poly_iff.mp hx k
      have hlt2 : c⁻¹ < ‖x‖⁻¹ * unitRadius d := by
        calc c⁻¹ < ‖x‖⁻¹ * inner ℝ x (ν k) := hinner ▸ hlt
          _ < ‖x‖⁻¹ * unitRadius d := mul_lt_mul_of_pos_left hxk (inv_pos.mpr hxn)
      have hlt3 : c⁻¹ * ‖x‖ < ‖x‖⁻¹ * unitRadius d * ‖x‖ := mul_lt_mul_of_pos_right hlt2 hxn
      have hcancel : ‖x‖⁻¹ * unitRadius d * ‖x‖ = unitRadius d := by field_simp [hxn.ne']
      linarith
  have hsub_ball : dilate c (unitBall d) ⊆ Metric.ball (0 : E d) (c * unitRadius d) := by
    intro x hx
    have hx' : c⁻¹ • x ∈ Metric.ball (0 : E d) (unitRadius d) := mem_dilate_iff.mp hx
    rw [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc0.le)] at hx'
    rw [Metric.mem_ball, dist_zero_right]
    have hmul := mul_lt_mul_of_pos_left hx' hc0
    rwa [mul_inv_cancel_left₀ hc0.ne'] at hmul
  have hbdd : Bornology.IsBounded (poly ν (fun _ => unitRadius d)) :=
    Metric.isBounded_ball.subset (hsub_dil.trans hsub_ball)
  have hB_sub : unitBall d ⊆ poly ν (fun _ => unitRadius d) := by
    intro x hx
    rw [mem_poly_iff]
    intro k
    have hx' : x ∈ Metric.ball (0 : E d) (unitRadius d) := hx
    rw [Metric.mem_ball, dist_zero_right] at hx'
    calc inner ℝ x (ν k) ≤ ‖x‖ * ‖ν k‖ := real_inner_le_norm x (ν k)
      _ = ‖x‖ := by rw [hν k, mul_one]
      _ < unitRadius d := hx'
  have hvol_dil : volume (dilate c (unitBall d)) = ENNReal.ofReal (c ^ d) := by
    rw [volume_dilate hc0, volume_unitBall hd1, mul_one]
  have hvol_le : volume.real (poly ν (fun _ => unitRadius d)) ≤ 1 + ε := by
    have h1 : (volume (poly ν (fun _ => unitRadius d))).toReal ≤ (volume (dilate c (unitBall d))).toReal :=
      ENNReal.toReal_mono (by rw [hvol_dil]; exact ENNReal.ofReal_ne_top) (measure_mono hsub_dil)
    rw [hvol_dil, ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1.trans hη_pow
  exact ⟨t.card, ν, hν, hinj, hbdd, hB_sub, hvol_le⟩

/-- For large `R` there are sets of volume `R^d` whose excess is close to `s_{γ,d} Per(B) R^{d-1}`. They carry states
with the trace and the kinetic energy of the free Fermi sea up to surface terms, also at other energies. -/
theorem upper_set [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) {ξ : ℝ} (hξ : 0 < ξ) : ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧
    ∀ R : ℝ, R₀ ≤ R → ∃ Ω : Set (E d), IsOpen Ω ∧ volume Ω = ENNReal.ofReal (R ^ d) ∧
      excess γ Ω ≤ (surfaceConst γ d * (perimeter (unitBall d)).toReal + ξ) * R ^ (d - 1) ∧
      (γ = 1 → ∃ T K : ℝ, Achieves Ω T K ∧
        seaEnergy d 1 * R ^ d - (T - K) ≤ (surfaceConst γ d * (perimeter (unitBall d)).toReal + ξ) * R ^ (d - 1) ∧
        |T - seaDensity d 1 * R ^ d| ≤ C * R ^ (d - 1)) ∧
      (∀ τ ∈ Ioc (0 : ℝ) 2, ∃ T K : ℝ, Achieves Ω T K ∧
        |T - seaDensity d τ * R ^ d| ≤ C * R ^ (d - 1) ∧ |K - seaKinetic d τ * R ^ d| ≤ C * R ^ (d - 1)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_pos : 0 < γ := by linarith
  let r : ℝ := unitRadius d
  let s : ℝ := surfaceConst γ d
  let PB : ℝ := (perimeter (unitBall d)).toReal
  have hr : 0 < r := unitRadius_pos hd1
  have hs : 0 < s := surfaceConst_pos hd hγ
  have hPB_ge : (d : ℝ) / r ≤ PB := perimeter_unitBall_ge hd1
  have hPB_pos : 0 < PB := lt_of_lt_of_le (by positivity) hPB_ge
  let ε : ℝ := min 1 (ξ / (2 * (s + 2) * PB))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε_bound : (s + ε) * (1 + ε) * PB ≤ s * PB + ξ / 2 := by
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ ξ / (2 * (s + 2) * PB) := min_le_right _ _
    have hε3 : ε * (2 * (s + 2) * PB) ≤ ξ := (le_div_iff₀ (by positivity)).mp hε2
    have hε4 : (s + 1 + ε) * ε ≤ (s + 2) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    have hε5 : (s + 1 + ε) * ε * PB ≤ (s + 2) * ε * PB := mul_le_mul_of_nonneg_right hε4 hPB_pos.le
    have hident : (s + ε) * (1 + ε) * PB = s * PB + (s + 1 + ε) * ε * PB := by ring
    have hident2 : ε * (2 * (s + 2) * PB) = 2 * ((s + 2) * ε * PB) := by ring
    linarith
  obtain ⟨m, ν, hν, hinj, hbddP, hB_sub, hV_le⟩ := ball_polytope hd hε
  let P : Set (E d) := poly ν (fun _ => r)
  have hP_vol_ne_top : volume P ≠ ⊤ := isBounded_volume_ne_top hbddP
  let V : ℝ := volume.real P
  have hV_ge : 1 ≤ V := by
    have h1 : (volume (unitBall d)).toReal ≤ (volume P).toReal :=
      ENNReal.toReal_mono hP_vol_ne_top (measure_mono hB_sub)
    rw [volume_unitBall hd1, ENNReal.toReal_one] at h1
    exact h1
  have hV_pos : 0 < V := by linarith
  let κ : ℝ := V ^ ((d : ℝ)⁻¹)
  have hκ_ge : 1 ≤ κ := Real.one_le_rpow hV_ge (by positivity)
  have hκ_pos : 0 < κ := by linarith
  have hκ_pow : κ ^ d = V := by
    dsimp [κ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV_pos.le, inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
  have hκ_le : κ ≤ 1 + ε := by
    have hinv_le : ((d : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd1)
    calc κ ≤ V ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV_ge hinv_le
      _ = V := Real.rpow_one V
      _ ≤ 1 + ε := hV_le
  obtain ⟨c, hc_en⟩ := exists_cell_lt hd hγ hε
  obtain ⟨C₁, R₁, hC₁, hR₁, hrec⟩ := recovery hd c hν hinj (fun _ => hr) hbddP
  obtain ⟨C₂, hC₂, hcube⟩ := small_cube hd1
  let C₃ : ℝ := (C₁ + 1) / κ
  have hC₃ : 0 < C₃ := by positivity
  let C₄ : ℝ := (d : ℝ) * (C₁ + 1) + C₁
  have hC₄ : 0 < C₄ := by positivity
  let C : ℝ := C₁ + C₂ * (1 + C₄)
  have hC : 0 < C := by positivity
  let M_sqrt : ℝ := 8 * γ * C₂ * (1 + C₄) / ξ
  let R₀ : ℝ := max (max 1 (κ * (max R₁ (2 / r) + C₃))) (max (4 * γ * C₁ / ξ) (M_sqrt ^ 2))
  have hR₀_ge1 : 1 ≤ R₀ := (le_max_left 1 _).trans (le_max_left _ _)
  have hint_const : ∀ b : ℝ, ∫ _ : ℝ, b ∂(rieszMeasure γ) = γ * b := fun b => by
    rw [integral_const, smul_eq_mul]
    change (rieszMeasure γ univ).toReal * b = γ * b
    rw [rieszMeasure_univ hγ, ENNReal.toReal_ofReal hγ_pos.le]
  refine ⟨C, R₀, hC, hR₀_ge1, fun R hR => ?_⟩
  have hR_ge1 : 1 ≤ R := hR₀_ge1.trans hR
  have hR_pos : 0 < R := by linarith
  have hR_kap : κ * (max R₁ (2 / r) + C₃) ≤ R :=
    ((le_max_right 1 _).trans (le_max_left _ _)).trans hR
  have hR_err1 : 4 * γ * C₁ / ξ ≤ R :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR_err2 : M_sqrt ^ 2 ≤ R :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  let R' : ℝ := R / κ - C₃
  have hR'_ge_max : max R₁ (2 / r) ≤ R' := by
    have hdiv : max R₁ (2 / r) + C₃ ≤ R / κ :=
      (le_div_iff₀ hκ_pos).mpr (by rw [mul_comm]; exact hR_kap)
    dsimp [R']
    linarith
  have hR'_ge_R₁ : R₁ ≤ R' := (le_max_left _ _).trans hR'_ge_max
  have hR'_ge_2r : 2 / r ≤ R' := (le_max_right _ _).trans hR'_ge_max
  have hR'_ge1 : 1 ≤ R' := hR₁.trans hR'_ge_R₁
  have hR'_pos : 0 < R' := by linarith
  have hR'_le_div : R' ≤ R / κ := by dsimp [R']; linarith
  have hR'_le_R : R' ≤ R := hR'_le_div.trans (div_le_self hR_pos.le hκ_ge)
  have hR'_sub_pos : 0 < R' - 1 / r := by
    have hlt : 1 / r < 2 / r := div_lt_div_of_pos_right (by norm_num) hr
    linarith
  have hκR' : κ * R' = R - (C₁ + 1) := by
    dsimp [R', C₃]
    rw [mul_sub, mul_div_cancel₀ _ hκ_pos.ne', mul_div_cancel₀ _ hκ_pos.ne']
  obtain ⟨Ω', N, hΩ'_open, hΩ'_ne, hΩ'_bdd, hΩ'_symm, _, hN_le, hΩ'_rec1, hΩ'_rec2⟩ :=
    hrec R' hR'_ge_R₁
  have hΩ'_vol_ne_top : volume Ω' ≠ ⊤ := isBounded_volume_ne_top hΩ'_bdd
  have hdil_vol : volume (dilate R' P) = ENNReal.ofReal (R' ^ d) * volume P :=
    volume_dilate hR'_pos P
  have hdil_vol_ne_top : volume (dilate R' P) ≠ ⊤ := by
    rw [hdil_vol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_vol_ne_top
  have hdil_vol_real : volume.real (dilate R' P) = (R - (C₁ + 1)) ^ d := by
    change (volume (dilate R' P)).toReal = _
    rw [hdil_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hVeq : (volume P).toReal = V := rfl
    rw [hVeq, ← hκ_pow, ← mul_pow, mul_comm R' κ, hκR']
  have hvol_diff : |volume.real Ω' - (R - (C₁ + 1)) ^ d| ≤ C₁ * R' ^ (d - 1) := by
    rw [← hdil_vol_real]
    exact (abs_volume_real_sub_le hΩ'_vol_ne_top hdil_vol_ne_top).trans hΩ'_symm
  let v : ℝ := R ^ d - volume.real Ω'
  have hR'_pow_le : R' ^ (d - 1) ≤ R ^ (d - 1) := pow_le_pow_left₀ hR'_pos.le hR'_le_R _
  have hv_pos : 0 < v := by
    have h1 : volume.real Ω' ≤ (R - (C₁ + 1)) ^ d + C₁ * R' ^ (d - 1) := by
      linarith [(abs_sub_le_iff.mp hvol_diff).1]
    have h2 : (C₁ + 1) * R ^ (d - 1) ≤ R ^ d - (R - (C₁ + 1)) ^ d := by
      have hpos : 0 ≤ R - (C₁ + 1) := by linarith [mul_pos hκ_pos hR'_pos]
      have hsub := pow_sub_pow_ge (a := R - (C₁ + 1)) (b := R) hpos (by linarith) hd1
      rwa [show R - (R - (C₁ + 1)) = C₁ + 1 by ring] at hsub
    have h2' : C₁ * R ^ (d - 1) + R ^ (d - 1) ≤ R ^ d - (R - (C₁ + 1)) ^ d := by
      rwa [show (C₁ + 1) * R ^ (d - 1) = C₁ * R ^ (d - 1) + R ^ (d - 1) by ring] at h2
    have h3 : C₁ * R' ^ (d - 1) ≤ C₁ * R ^ (d - 1) := mul_le_mul_of_nonneg_left hR'_pow_le hC₁.le
    have h4 : 0 < R ^ (d - 1) := by positivity
    dsimp [v]
    linarith
  have hv_le : v ≤ C₄ * R ^ (d - 1) := by
    have h1 : (R - (C₁ + 1)) ^ d - C₁ * R' ^ (d - 1) ≤ volume.real Ω' := by
      linarith [(abs_sub_le_iff.mp hvol_diff).2]
    have h2 : R ^ d - (R - (C₁ + 1)) ^ d ≤ (d : ℝ) * (C₁ + 1) * R ^ (d - 1) := by
      have hpos : 0 ≤ R - (C₁ + 1) := by linarith [mul_pos hκ_pos hR'_pos]
      have hsub := pow_sub_pow_le (a := R - (C₁ + 1)) (b := R) hpos (by linarith) d
      rwa [show R - (R - (C₁ + 1)) = C₁ + 1 by ring] at hsub
    have h3 : C₁ * R' ^ (d - 1) ≤ C₁ * R ^ (d - 1) := mul_le_mul_of_nonneg_left hR'_pow_le hC₁.le
    have hC4eq : C₄ * R ^ (d - 1) = (d : ℝ) * (C₁ + 1) * R ^ (d - 1) + C₁ * R ^ (d - 1) := by
      dsimp [C₄]; ring
    dsimp [v]
    linarith
  obtain ⟨Q, hQ_open, hQ_ne, hQ_bdd, hQ_vol, hQ_ach⟩ := hcube v hv_pos
  obtain ⟨y, hdisj⟩ := exists_disjoint_translate hΩ'_bdd hQ_bdd
  let Q' : Set (E d) := translate Q y
  have hQ'_open : IsOpen Q' := hQ_open.preimage (continuous_id.sub continuous_const)
  have hQ'_ne : Q'.Nonempty := by
    obtain ⟨q, hq⟩ := hQ_ne
    exact ⟨q + y, by rw [mem_translate_iff]; simpa using hq⟩
  have hQ'_vol : volume Q' = ENNReal.ofReal v := by
    rw [volume_translate, hQ_vol]
  have hQ'_vol_ne_top : volume Q' ≠ ⊤ := by
    rw [hQ'_vol]
    exact ENNReal.ofReal_ne_top
  have hQ_vol_ne_top : volume Q ≠ ⊤ := by
    rw [hQ_vol]
    exact ENNReal.ofReal_ne_top
  have hQ_vol_real : volume.real Q = v := by
    change (volume Q).toReal = v
    rw [hQ_vol, ENNReal.toReal_ofReal hv_pos.le]
  let Ω : Set (E d) := Ω' ∪ Q'
  have hΩ_open : IsOpen Ω := hΩ'_open.union hQ'_open
  have hΩ_vol : volume Ω = ENNReal.ofReal (R ^ d) := by
    rw [measure_union hdisj hQ'_open.measurableSet, hQ'_vol]
    have hΩ'_eq : volume Ω' = ENNReal.ofReal (volume.real Ω') :=
      (ENNReal.ofReal_toReal hΩ'_vol_ne_top).symm
    have hΩ'_nonneg : 0 ≤ volume.real Ω' := ENNReal.toReal_nonneg
    rw [hΩ'_eq, ← ENNReal.ofReal_add hΩ'_nonneg hv_pos.le]
    congr 1
    dsimp [v]
    ring
  obtain ⟨hinner_set, hdiff_vol⟩ := poly_shell_volume hr hR'_sub_pos hbddP
  let S_N : ℝ := ((∑ k, N k : ℕ) : ℝ)
  have hSN_nonneg : 0 ≤ S_N := Nat.cast_nonneg _
  have hSN_bound : S_N * (2 * c.S) ^ (d - 1) ≤ (1 + ε) * PB * R ^ (d - 1) := by
    have h1 : S_N * (2 * c.S) ^ (d - 1) ≤ ∑ k, volume.real (faceLayer ν (fun _ => r) R' k) := by
      dsimp [S_N]
      rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => hN_le k
    have h2 : ∑ k, volume.real (faceLayer ν (fun _ => r) R' k) ≤ V * (R' ^ d - (R' - 1 / r) ^ d) := by
      calc ∑ k, volume.real (faceLayer ν (fun _ => r) R' k)
          ≤ volume.real (dilate R' P \ {x | ∀ k, inner ℝ x (ν k) < R' * r - 1}) :=
            sum_faceLayer_le hν hbddP hR'_pos
        _ = volume.real (dilate R' P \ dilate (R' - 1 / r) P) := by rw [hinner_set]
        _ = V * (R' ^ d - (R' - 1 / r) ^ d) := hdiff_vol
    have h3 : R' ^ d - (R' - 1 / r) ^ d ≤ ((d : ℝ) / r) * R' ^ (d - 1) := by
      have hsub_le := pow_sub_pow_le (a := R' - 1 / r) (b := R') hR'_sub_pos.le
        (by linarith [one_div_pos.mpr hr]) d
      have hsub : R' - (R' - 1 / r) = 1 / r := by ring
      rw [hsub] at hsub_le
      calc R' ^ d - (R' - 1 / r) ^ d ≤ (d : ℝ) * (1 / r) * R' ^ (d - 1) := hsub_le
        _ = ((d : ℝ) / r) * R' ^ (d - 1) := by ring
    have h4 : R' ^ (d - 1) ≤ (R / κ) ^ (d - 1) := pow_le_pow_left₀ hR'_pos.le hR'_le_div _
    have h5 : V * (R / κ) ^ (d - 1) = κ * R ^ (d - 1) := by
      have hκpow_ne : κ ^ (d - 1) ≠ 0 := pow_ne_zero _ hκ_pos.ne'
      have hpow_split : V = κ * κ ^ (d - 1) := by
        rw [← hκ_pow]
        conv_lhs => rw [show d = (d - 1) + 1 by omega]
        rw [pow_succ']
      rw [div_pow, hpow_split]
      calc κ * κ ^ (d - 1) * (R ^ (d - 1) / κ ^ (d - 1))
          = κ * (κ ^ (d - 1) * (R ^ (d - 1) / κ ^ (d - 1))) := by ring
        _ = κ * R ^ (d - 1) := by rw [mul_div_cancel₀ _ hκpow_ne]
    calc S_N * (2 * c.S) ^ (d - 1)
        ≤ V * (R' ^ d - (R' - 1 / r) ^ d) := h1.trans h2
      _ ≤ V * (((d : ℝ) / r) * R' ^ (d - 1)) := mul_le_mul_of_nonneg_left h3 hV_pos.le
      _ ≤ V * (((d : ℝ) / r) * (R / κ) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) hV_pos.le
      _ = ((d : ℝ) / r) * (V * (R / κ) ^ (d - 1)) := by ring
      _ = ((d : ℝ) / r) * (κ * R ^ (d - 1)) := by rw [h5]
      _ = κ * ((d : ℝ) / r) * R ^ (d - 1) := by ring
      _ ≤ (1 + ε) * PB * R ^ (d - 1) := by
          have hκPB : κ * ((d : ℝ) / r) ≤ (1 + ε) * PB :=
            mul_le_mul hκ_le hPB_ge (by positivity) (by linarith)
          exact mul_le_mul_of_nonneg_right hκPB (by positivity)
  have hSN_en : S_N * c.cellEnergy γ ≤ (s * PB + ξ / 2) * R ^ (d - 1) := by
    calc S_N * c.cellEnergy γ
        ≤ S_N * ((s + ε) * (2 * c.S) ^ (d - 1)) := mul_le_mul_of_nonneg_left hc_en hSN_nonneg
      _ = (s + ε) * (S_N * (2 * c.S) ^ (d - 1)) := by ring
      _ ≤ (s + ε) * ((1 + ε) * PB * R ^ (d - 1)) := mul_le_mul_of_nonneg_left hSN_bound (by positivity)
      _ = ((s + ε) * (1 + ε) * PB) * R ^ (d - 1) := by ring
      _ ≤ (s * PB + ξ / 2) * R ^ (d - 1) := mul_le_mul_of_nonneg_right hε_bound (by positivity)
  obtain ⟨h1v_rpow_simple, h1v_rpow⟩ := rpow_one_sub_inv_le hd hC₄ hR_ge1 hv_pos hv_le
  have herr1 : γ * C₁ * R' ^ (d - 2) ≤ (ξ / 4) * R ^ (d - 1) := by
    have h1 : R' ^ (d - 2) ≤ R ^ (d - 2) := pow_le_pow_left₀ hR'_pos.le hR'_le_R _
    have h2 : R ^ (d - 1) = R ^ (d - 2) * R := by
      conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega]
      rw [pow_succ]
    have h3 : 4 * γ * C₁ ≤ ξ * R := by
      have htmp : 4 * γ * C₁ ≤ R * ξ := (div_le_iff₀ hξ).mp hR_err1
      rwa [mul_comm R ξ] at htmp
    have h4 : γ * C₁ ≤ (ξ / 4) * R := by
      have h3' : 4 * (γ * C₁) ≤ 4 * ((ξ / 4) * R) := by
        calc 4 * (γ * C₁) = 4 * γ * C₁ := by ring
          _ ≤ ξ * R := h3
          _ = 4 * ((ξ / 4) * R) := by ring
      linarith
    calc γ * C₁ * R' ^ (d - 2)
        ≤ γ * C₁ * R ^ (d - 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((ξ / 4) * R) * R ^ (d - 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (ξ / 4) * (R ^ (d - 2) * R) := by ring
      _ = (ξ / 4) * R ^ (d - 1) := by rw [h2]
  have herr2 : 2 * γ * C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) ≤ (ξ / 4) * R ^ (d - 1) := by
    have hM_pos : 0 < M_sqrt := by positivity
    have hsqrt : M_sqrt ≤ Real.sqrt R := by
      calc M_sqrt = Real.sqrt (M_sqrt ^ 2) := (Real.sqrt_sq hM_pos.le).symm
        _ ≤ Real.sqrt R := Real.sqrt_le_sqrt hR_err2
    have hsqrt_pos : 0 < Real.sqrt R := lt_of_lt_of_le hM_pos hsqrt
    have hcoeff : 2 * γ * C₂ * (1 + C₄) / Real.sqrt R ≤ ξ / 4 := by
      rw [div_le_iff₀ hsqrt_pos]
      have hMeq : ξ / 4 * M_sqrt = 2 * γ * C₂ * (1 + C₄) := by
        dsimp [M_sqrt]
        calc ξ / 4 * (8 * γ * C₂ * (1 + C₄) / ξ)
            = (ξ * (8 * γ * C₂ * (1 + C₄) / ξ)) / 4 := by ring
          _ = (8 * γ * C₂ * (1 + C₄)) / 4 := by rw [mul_div_cancel₀ _ hξ.ne']
          _ = 2 * γ * C₂ * (1 + C₄) := by ring
      rw [← hMeq]
      exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
    calc 2 * γ * C₂ * (1 + v) ^ (1 - 1 / (d : ℝ))
        ≤ 2 * γ * C₂ * ((1 + C₄) * (R ^ (d - 1) / Real.sqrt R)) :=
          mul_le_mul_of_nonneg_left h1v_rpow (by positivity)
      _ = (2 * γ * C₂ * (1 + C₄) / Real.sqrt R) * R ^ (d - 1) := by ring
      _ ≤ (ξ / 4) * R ^ (d - 1) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hQ_en : ∀ θ ∈ Ioc (0 : ℝ) 1, ∃ T K : ℝ, Achieves Q T K ∧
      seaEnergy d θ * v - (θ * T - K) ≤ 2 * C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) ∧
      |T - seaDensity d θ * v| ≤ C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) := by
    intro θ hθ
    obtain ⟨T, K, hach, hT, hK⟩ := hQ_ach θ ⟨hθ.1, by linarith [hθ.2]⟩
    refine ⟨T, K, hach, ?_, hT⟩
    have hse : seaEnergy d θ = θ * seaDensity d θ - seaKinetic d θ := seaEnergy_eq θ hθ.1.le
    have hT1 : seaDensity d θ * v - T ≤ C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) := by
      linarith [(abs_sub_le_iff.mp hT).2]
    have hK1 : K - seaKinetic d θ * v ≤ C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) := by
      linarith [(abs_sub_le_iff.mp hK).1]
    have hC2_nonneg : 0 ≤ C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) :=
      mul_nonneg hC₂.le (Real.rpow_nonneg (by linarith) _)
    have hθT : θ * (seaDensity d θ * v - T) ≤ 1 * (C₂ * (1 + v) ^ (1 - 1 / (d : ℝ))) := by
      calc θ * (seaDensity d θ * v - T)
          ≤ θ * (C₂ * (1 + v) ^ (1 - 1 / (d : ℝ))) := mul_le_mul_of_nonneg_left hT1 hθ.1.le
        _ ≤ 1 * (C₂ * (1 + v) ^ (1 - 1 / (d : ℝ))) := mul_le_mul_of_nonneg_right hθ.2 hC2_nonneg
    have hid : (θ * seaDensity d θ - seaKinetic d θ) * v - (θ * T - K) =
        θ * (seaDensity d θ * v - T) + (K - seaKinetic d θ * v) := by ring
    have h2eq : 2 * C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) =
        1 * (C₂ * (1 + v) ^ (1 - 1 / (d : ℝ))) + C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) := by ring
    rw [hse, hid]
    linarith
  have hexcess_Ω' : excess γ Ω' ≤ (s * PB + ξ / 2) * R ^ (d - 1) + γ * C₁ * R' ^ (d - 2) := by
    haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure hγ
    have hint : Integrable (fun θ => S_N * (c.sea θ + c.states θ) + C₁ * R' ^ (d - 2)) (rieszMeasure γ) :=
      ((c.integrable hγ).const_mul S_N).add (integrable_const _)
    have h1 : excess γ Ω' ≤ ∫ θ, (S_N * (c.sea θ + c.states θ) + C₁ * R' ^ (d - 2)) ∂(rieszMeasure γ) := by
      refine excess_le_of_achieves hd1 hγ hΩ'_open hΩ'_ne hΩ'_vol_ne_top hint fun θ hθ => ?_
      obtain ⟨T, K, hach, hbound, _⟩ := hΩ'_rec1 θ hθ
      exact ⟨T, K, hach, hbound⟩
    have h2 : ∫ θ, (S_N * (c.sea θ + c.states θ) + C₁ * R' ^ (d - 2)) ∂(rieszMeasure γ) =
        S_N * c.cellEnergy γ + γ * C₁ * R' ^ (d - 2) := by
      rw [integral_add ((c.integrable hγ).const_mul S_N) (integrable_const _),
        integral_const_mul, hint_const]
      change S_N * c.cellEnergy γ + γ * (C₁ * R' ^ (d - 2)) = _
      ring
    linarith
  have hexcess_Q' : excess γ Q' ≤ 2 * γ * C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) := by
    rw [excess_translate]
    haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure hγ
    have h1 : excess γ Q ≤ ∫ _ : ℝ, (2 * C₂ * (1 + v) ^ (1 - 1 / (d : ℝ))) ∂(rieszMeasure γ) := by
      refine excess_le_of_achieves hd1 hγ hQ_open hQ_ne hQ_vol_ne_top (integrable_const _) fun θ hθ => ?_
      obtain ⟨T, K, hach, hbound, _⟩ := hQ_en θ hθ
      exact ⟨T, K, hach, by rwa [hQ_vol_real]⟩
    rw [hint_const] at h1
    calc excess γ Q ≤ γ * (2 * C₂ * (1 + v) ^ (1 - 1 / (d : ℝ))) := h1
      _ = 2 * γ * C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) := by ring
  have hexcess_Ω : excess γ Ω ≤ (s * PB + ξ) * R ^ (d - 1) := by
    have h1 : excess γ Ω ≤ excess γ Ω' + excess γ Q' :=
      excess_union_le hd1 hγ hΩ'_open hΩ'_ne hΩ'_vol_ne_top hQ'_open hQ'_ne hQ'_vol_ne_top hdisj
    have hid : (s * PB + ξ / 2) * R ^ (d - 1) + (ξ / 4) * R ^ (d - 1) + (ξ / 4) * R ^ (d - 1) =
        (s * PB + ξ) * R ^ (d - 1) := by ring
    linarith
  have hvol_sum : R ^ d = volume.real Ω' + v := by dsimp [v]; ring
  have hC_id : C₁ * R ^ (d - 1) + C₂ * ((1 + C₄) * R ^ (d - 1)) = C * R ^ (d - 1) := by
    dsimp [C]; ring
  refine ⟨Ω, hΩ_open, hΩ_vol, hexcess_Ω, ?_, ?_⟩
  · intro hγ1
    obtain ⟨T₁, K₁, hach₁, hen₁, hT₁⟩ := hΩ'_rec1 1 ⟨by norm_num, le_rfl⟩
    obtain ⟨T₂, K₂, hach₂, hen₂, hT₂⟩ := hQ_en 1 ⟨by norm_num, le_rfl⟩
    have hach₂' : Achieves Q' T₂ K₂ := translate_achieves y hach₂
    refine ⟨T₁ + T₂, K₁ + K₂,
      achieves_union hd1 hΩ'_open hΩ'_ne hΩ'_vol_ne_top hQ'_open hQ'_ne hQ'_vol_ne_top hdisj hach₁ hach₂', ?_, ?_⟩
    · have hcell : c.sea 1 + c.states 1 = c.cellEnergy γ := by
        rw [hγ1]
        exact cellEnergy_one_eq c
      have hid : seaEnergy d 1 * R ^ d - (T₁ + T₂ - (K₁ + K₂)) =
          (seaEnergy d 1 * volume.real Ω' - (1 * T₁ - K₁)) + (seaEnergy d 1 * v - (1 * T₂ - K₂)) := by
        rw [hvol_sum]; ring
      have h1 : seaEnergy d 1 * volume.real Ω' - (1 * T₁ - K₁) ≤ S_N * c.cellEnergy γ + γ * C₁ * R' ^ (d - 2) := by
        rw [← hcell]
        calc seaEnergy d 1 * volume.real Ω' - (1 * T₁ - K₁)
            ≤ S_N * (c.sea 1 + c.states 1) + C₁ * R' ^ (d - 2) := hen₁
          _ = S_N * (c.sea 1 + c.states 1) + γ * C₁ * R' ^ (d - 2) := by rw [hγ1, one_mul]
      have h2 : seaEnergy d 1 * v - (1 * T₂ - K₂) ≤ 2 * γ * C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) := by
        calc seaEnergy d 1 * v - (1 * T₂ - K₂)
            ≤ 2 * C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) := hen₂
          _ = 2 * γ * C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) := by rw [hγ1, mul_one]
      have hid2 : (s * PB + ξ / 2) * R ^ (d - 1) + (ξ / 4) * R ^ (d - 1) + (ξ / 4) * R ^ (d - 1) =
          (s * PB + ξ) * R ^ (d - 1) := by ring
      linarith
    · have hid : T₁ + T₂ - seaDensity d 1 * R ^ d =
          (T₁ - seaDensity d 1 * volume.real Ω') + (T₂ - seaDensity d 1 * v) := by
        rw [hvol_sum]; ring
      calc |T₁ + T₂ - seaDensity d 1 * R ^ d|
          = |(T₁ - seaDensity d 1 * volume.real Ω') + (T₂ - seaDensity d 1 * v)| := by rw [hid]
        _ ≤ |T₁ - seaDensity d 1 * volume.real Ω'| + |T₂ - seaDensity d 1 * v| := abs_add_le _ _
        _ ≤ C₁ * R' ^ (d - 1) + C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) := add_le_add hT₁ hT₂
        _ ≤ C₁ * R ^ (d - 1) + C₂ * ((1 + C₄) * R ^ (d - 1)) :=
            add_le_add (mul_le_mul_of_nonneg_left hR'_pow_le hC₁.le)
              (mul_le_mul_of_nonneg_left h1v_rpow_simple hC₂.le)
        _ = C * R ^ (d - 1) := hC_id
  · intro τ hτ
    obtain ⟨T₁, K₁, hach₁, hT₁, hK₁⟩ := hΩ'_rec2 τ hτ
    obtain ⟨T₂, K₂, hach₂, hT₂, hK₂⟩ := hQ_ach τ hτ
    have hach₂' : Achieves Q' T₂ K₂ := translate_achieves y hach₂
    refine ⟨T₁ + T₂, K₁ + K₂,
      achieves_union hd1 hΩ'_open hΩ'_ne hΩ'_vol_ne_top hQ'_open hQ'_ne hQ'_vol_ne_top hdisj hach₁ hach₂', ?_, ?_⟩
    · have hid : T₁ + T₂ - seaDensity d τ * R ^ d =
          (T₁ - seaDensity d τ * volume.real Ω') + (T₂ - seaDensity d τ * v) := by
        rw [hvol_sum]; ring
      calc |T₁ + T₂ - seaDensity d τ * R ^ d|
          = |(T₁ - seaDensity d τ * volume.real Ω') + (T₂ - seaDensity d τ * v)| := by rw [hid]
        _ ≤ |T₁ - seaDensity d τ * volume.real Ω'| + |T₂ - seaDensity d τ * v| := abs_add_le _ _
        _ ≤ C₁ * R' ^ (d - 1) + C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) := add_le_add hT₁ hT₂
        _ ≤ C₁ * R ^ (d - 1) + C₂ * ((1 + C₄) * R ^ (d - 1)) :=
            add_le_add (mul_le_mul_of_nonneg_left hR'_pow_le hC₁.le)
              (mul_le_mul_of_nonneg_left h1v_rpow_simple hC₂.le)
        _ = C * R ^ (d - 1) := hC_id
    · have hid : K₁ + K₂ - seaKinetic d τ * R ^ d =
          (K₁ - seaKinetic d τ * volume.real Ω') + (K₂ - seaKinetic d τ * v) := by
        rw [hvol_sum]; ring
      calc |K₁ + K₂ - seaKinetic d τ * R ^ d|
          = |(K₁ - seaKinetic d τ * volume.real Ω') + (K₂ - seaKinetic d τ * v)| := by rw [hid]
        _ ≤ |K₁ - seaKinetic d τ * volume.real Ω'| + |K₂ - seaKinetic d τ * v| := abs_add_le _ _
        _ ≤ C₁ * R' ^ (d - 1) + C₂ * (1 + v) ^ (1 - 1 / (d : ℝ)) := add_le_add hK₁ hK₂
        _ ≤ C₁ * R ^ (d - 1) + C₂ * ((1 + C₄) * R ^ (d - 1)) :=
            add_le_add (mul_le_mul_of_nonneg_left hR'_pow_le hC₁.le)
              (mul_le_mul_of_nonneg_left h1v_rpow_simple hC₂.le)
        _ = C * R ^ (d - 1) := hC_id

end OptimalBalls

end
