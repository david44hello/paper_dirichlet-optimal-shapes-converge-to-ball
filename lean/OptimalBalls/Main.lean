-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Compactness
public import OptimalBalls.Upper
public import OptimalBalls.Remainder

/-! # Theorems 1.2, 1.3 and 1.4 of the paper -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

private lemma dilate_one (A : Set (E d)) : dilate 1 A = A := by
  ext x
  simp [dilate]

private lemma sqrt_pow_sub_one {lam : ℝ} (hlam : 0 < lam) (hd : 1 ≤ d) :
    Real.sqrt lam ^ (d - 1) = lam ^ (((d : ℝ) - 1) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le, Nat.cast_sub hd, Nat.cast_one]
  congr 1
  ring

private lemma rpow_mul_sqrt_pow {γ lam : ℝ} (hlam : 0 < lam) (hd : 1 ≤ d) :
    lam ^ γ * Real.sqrt lam ^ (d - 1) = lam ^ (γ + ((d : ℝ) - 1) / 2) := by
  rw [sqrt_pow_sub_one hlam hd, ← Real.rpow_add hlam]

private lemma rpow_neg_mul_rpow {γ lam : ℝ} (hlam : 0 < lam) (hd : 1 ≤ d) :
    lam ^ (-γ - ((d : ℝ) - 1) / 2) * lam ^ γ = (Real.sqrt lam ^ (d - 1))⁻¹ := by
  rw [← Real.rpow_add hlam, sqrt_pow_sub_one hlam hd, ← Real.rpow_neg hlam.le]
  congr 1
  ring

private lemma nonempty_of_volume_eq_one {Ω : Set (E d)} (hvol : volume Ω = 1) : Ω.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  simp [h] at hvol

private lemma tendsto_atTop_of_ge_nat {f : ℕ → ℝ} (hf : ∀ n : ℕ, (n : ℝ) + 1 ≤ f n) :
    Tendsto f atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil b, fun n hn => by
    have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
    have h2 : (Nat.ceil b : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith [hf n]⟩

private lemma tendsto_sqrt_comp {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => Real.sqrt (f n)) atTop atTop :=
  tendsto_atTop.mpr fun b => by
    filter_upwards [hf.eventually (eventually_ge_atTop ((max b 0) ^ 2))] with n hn
    have hmb : 0 ≤ max b 0 := le_max_right b 0
    calc b ≤ max b 0 := le_max_left b 0
      _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq hmb).symm
      _ ≤ Real.sqrt (f n) := Real.sqrt_le_sqrt hn

/-- Formula (5.1) of the paper, lower bound, uniformly in all open sets of volume one. -/
theorem excess_lower_uniform [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d)
    (hiso : IsoperimetricInequality d) {ε : ℝ} (hε : 0 < ε) : ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    ∀ Ω : Set (E d), IsOpen Ω → volume Ω = 1 →
      (surfaceConst γ d * (perimeter (unitBall d)).toReal - ε) * R ^ (d - 1) ≤ excess γ (dilate R Ω) := by
  by_contra h
  have hex : ∀ n : ℕ, ∃ R : ℝ, (n : ℝ) + 1 ≤ R ∧ ∃ Ω : Set (E d), IsOpen Ω ∧ volume Ω = 1 ∧
      excess γ (dilate R Ω) < (surfaceConst γ d * (perimeter (unitBall d)).toReal - ε) * R ^ (d - 1) := by
    intro n
    by_contra hn
    apply h
    refine ⟨(n : ℝ) + 1, by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith, fun R hR Ω hΩ hvol => ?_⟩
    by_contra hlt
    exact hn ⟨R, hR, Ω, hΩ, hvol, not_le.mp hlt⟩
  let R : ℕ → ℝ := fun n => (hex n).choose
  have hRge : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n := fun n => (hex n).choose_spec.1
  let En : ℕ → Set (E d) := fun n => (hex n).choose_spec.2.choose
  have hopen : ∀ n, IsOpen (En n) := fun n => (hex n).choose_spec.2.choose_spec.1
  have hvol : ∀ n, volume (En n) = 1 := fun n => (hex n).choose_spec.2.choose_spec.2.1
  have hlt : ∀ n, excess γ (dilate (R n) (En n)) <
      (surfaceConst γ d * (perimeter (unitBall d)).toReal - ε) * R n ^ (d - 1) :=
    fun n => (hex n).choose_spec.2.choose_spec.2.2
  have hR : Tendsto R atTop atTop := tendsto_atTop_of_ge_nat hRge
  have hRpos : ∀ n : ℕ, 0 < R n := fun n => by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [hRge n]
  have hlim : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, excess γ (dilate (R n) (En n))
      ≤ (surfaceConst γ d * (perimeter (unitBall d)).toReal + δ) * R n ^ (d - 1) := by
    intro δ hδ
    refine Eventually.of_forall fun n => (hlt n).le.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (hRpos n).le _)
  have hconv := (compactness hd hγ hDG hiso hR hRpos hopen hvol hlim).2
  have hle : surfaceConst γ d * (perimeter (unitBall d)).toReal
      ≤ surfaceConst γ d * (perimeter (unitBall d)).toReal - ε :=
    le_of_tendsto hconv (Eventually.of_forall fun n =>
      ((div_lt_iff₀ (pow_pos (hRpos n) _)).mpr (hlt n)).le)
  linarith

theorem supRiesz_bddAbove {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (lam : ℝ) (hlam : 0 < lam) :
    BddAbove {s | ∃ Ω : Set (E d), IsOpen Ω ∧ volume Ω = 1 ∧ s = rieszMean γ Ω lam} := by
  obtain ⟨c, hc, hrem⟩ := remainder (d := d) hd hγ
  refine ⟨weylConst γ d * lam ^ (γ + (d : ℝ) / 2), ?_⟩
  intro s hs
  rcases hs with ⟨Ω, hΩ, hvol, rfl⟩
  have hne : Ω.Nonempty := nonempty_of_volume_eq_one hvol
  have hfin : volume Ω ≠ ⊤ := by simp [hvol]
  have hvr : volume.real Ω = 1 := by simp [Measure.real, hvol]
  have h1 := (hrem Ω hΩ hne hfin).1 lam hlam
  simp only [hvr, mul_one] at h1
  have hnonneg : 0 ≤ c * lam ^ γ * min (lam ^ ((d : ℝ) / 2))
      ((lam ^ ((d : ℝ) / 2)) ^ (1 - 1 / (d : ℝ))) := by
    have hpow1 : 0 ≤ lam ^ γ := Real.rpow_nonneg hlam.le _
    have hpow2 : 0 ≤ lam ^ ((d : ℝ) / 2) := Real.rpow_nonneg hlam.le _
    have hpow3 : 0 ≤ (lam ^ ((d : ℝ) / 2)) ^ (1 - 1 / (d : ℝ)) := Real.rpow_nonneg hpow2 _
    exact mul_nonneg (mul_nonneg hc.le hpow1) (le_min hpow2 hpow3)
  linarith

/-- **Theorem 1.2 (i)**: two terms of the asymptotics of the supremum. -/
theorem sup_asymptotics [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d)
    (hiso : IsoperimetricInequality d) :
    (fun lam : ℝ => supRiesz d γ lam - (weylConst γ d * lam ^ (γ + d / 2)
        - surfaceConst γ d * (perimeter (unitBall d)).toReal * lam ^ (γ + (d - 1) / 2)))
      =o[atTop] fun lam : ℝ => lam ^ (γ + (d - 1) / 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set s := surfaceConst γ d
  set PB := (perimeter (unitBall d)).toReal
  obtain ⟨R₁, hR₁_ge, hlow⟩ := excess_lower_uniform hd hγ hDG hiso hc
  obtain ⟨_, R₂, _, hR₂_ge, hupp⟩ := upper_set hd hγ hc
  filter_upwards [eventually_ge_atTop ((max R₁ R₂) ^ 2)] with lam hlam_ge
  have hRmax : 1 ≤ max R₁ R₂ := le_trans hR₁_ge (le_max_left _ _)
  have hlam : 0 < lam := by nlinarith
  set R := Real.sqrt lam
  have hR_eq : Real.sqrt lam = R := rfl
  have hRpos : 0 < R := Real.sqrt_pos.mpr hlam
  have hRge : max R₁ R₂ ≤ R := by
    calc max R₁ R₂ = Real.sqrt ((max R₁ R₂) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ R := Real.sqrt_le_sqrt hlam_ge
  have hR₁ : R₁ ≤ R := le_trans (le_max_left _ _) hRge
  have hR₂ : R₂ ≤ R := le_trans (le_max_right _ _) hRge
  have hpow : lam ^ γ * R ^ (d - 1) = lam ^ (γ + ((d : ℝ) - 1) / 2) :=
    rpow_mul_sqrt_pow hlam (by omega)
  have hlamγ : 0 ≤ lam ^ γ := Real.rpow_nonneg hlam.le _
  have hPnonneg : 0 ≤ lam ^ (γ + ((d : ℝ) - 1) / 2) := Real.rpow_nonneg hlam.le _
  obtain ⟨Ω₁, hΩ₁_open, hΩ₁_vol, hΩ₁_exc, _⟩ := hupp R hR₂
  let Ω₀ : Set (E d) := dilate R⁻¹ Ω₁
  have hΩ₀_open : IsOpen Ω₀ := isOpen_dilate (inv_pos.mpr hRpos) hΩ₁_open
  have hΩ₀_vol : volume Ω₀ = 1 := by
    dsimp only [Ω₀]
    rw [volume_dilate (inv_pos.mpr hRpos), hΩ₁_vol, ← ENNReal.ofReal_mul (by positivity),
      ← mul_pow, inv_mul_cancel₀ hRpos.ne', one_pow, ENNReal.ofReal_one]
  have hΩ₀_dil : dilate R Ω₀ = Ω₁ := by
    dsimp only [Ω₀]
    rw [dilate_dilate hRpos (inv_pos.mpr hRpos), mul_inv_cancel₀ hRpos.ne', dilate_one]
  have hΩ₀_scal := excess_scaling γ hlam Ω₀
  have hΩ₀_vr : volume.real Ω₀ = 1 := by simp [Measure.real, hΩ₀_vol]
  rw [hΩ₀_vr, mul_one, hR_eq, hΩ₀_dil] at hΩ₀_scal
  have hΩ₀_mul : lam ^ γ * excess γ Ω₁
      ≤ s * PB * lam ^ (γ + ((d : ℝ) - 1) / 2) + c * lam ^ (γ + ((d : ℝ) - 1) / 2) := by
    calc lam ^ γ * excess γ Ω₁
        ≤ lam ^ γ * ((s * PB + c) * R ^ (d - 1)) := mul_le_mul_of_nonneg_left hΩ₁_exc hlamγ
      _ = (s * PB + c) * (lam ^ γ * R ^ (d - 1)) := by ring
      _ = s * PB * lam ^ (γ + ((d : ℝ) - 1) / 2) + c * lam ^ (γ + ((d : ℝ) - 1) / 2) := by
        rw [hpow]; ring
  have hsup_ge : weylConst γ d * lam ^ (γ + (d : ℝ) / 2)
      - (s * PB * lam ^ (γ + ((d : ℝ) - 1) / 2) + c * lam ^ (γ + ((d : ℝ) - 1) / 2))
      ≤ supRiesz d γ lam := by
    have hmem : rieszMean γ Ω₀ lam ∈
        {t | ∃ Ω : Set (E d), IsOpen Ω ∧ volume Ω = 1 ∧ t = rieszMean γ Ω lam} :=
      ⟨Ω₀, hΩ₀_open, hΩ₀_vol, rfl⟩
    have hle : rieszMean γ Ω₀ lam ≤ supRiesz d γ lam := by
      rw [supRiesz]
      exact le_csSup (supRiesz_bddAbove hd hγ lam hlam) hmem
    linarith
  have hsup_le : supRiesz d γ lam ≤ weylConst γ d * lam ^ (γ + (d : ℝ) / 2)
      - (s * PB * lam ^ (γ + ((d : ℝ) - 1) / 2) - c * lam ^ (γ + ((d : ℝ) - 1) / 2)) := by
    rw [supRiesz]
    refine csSup_le ⟨rieszMean γ Ω₀ lam, Ω₀, hΩ₀_open, hΩ₀_vol, rfl⟩ ?_
    intro t ht
    rcases ht with ⟨Ω, hΩ_open, hΩ_vol, rfl⟩
    have hΩ_exc := hlow R hR₁ Ω hΩ_open hΩ_vol
    have hΩ_scal := excess_scaling γ hlam Ω
    have hΩ_vr : volume.real Ω = 1 := by simp [Measure.real, hΩ_vol]
    rw [hΩ_vr, mul_one, hR_eq] at hΩ_scal
    have hΩ_mul : s * PB * lam ^ (γ + ((d : ℝ) - 1) / 2) - c * lam ^ (γ + ((d : ℝ) - 1) / 2)
        ≤ lam ^ γ * excess γ (dilate R Ω) := by
      calc s * PB * lam ^ (γ + ((d : ℝ) - 1) / 2) - c * lam ^ (γ + ((d : ℝ) - 1) / 2)
          = (s * PB - c) * (lam ^ γ * R ^ (d - 1)) := by rw [hpow]; ring
        _ = lam ^ γ * ((s * PB - c) * R ^ (d - 1)) := by ring
        _ ≤ lam ^ γ * excess γ (dilate R Ω) := mul_le_mul_of_nonneg_left hΩ_exc hlamγ
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hPnonneg, abs_le]
  constructor <;> linarith

/-- **Theorem 1.2 (ii)**: nearly optimal sets converge to a ball in measure and up to translations. -/
theorem nearly_optimal_sets [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d)
    (hiso : IsoperimetricInequality d) (Ω : ℝ → Set (E d)) (hopen : ∀ lam, IsOpen (Ω lam))
    (hvol : ∀ lam, volume (Ω lam) = 1)
    (hopt : ∀ ε : ℝ, 0 < ε → ∀ᶠ lam in atTop,
      supRiesz d γ lam - ε * lam ^ (γ + (d - 1) / 2) ≤ rieszMean γ (Ω lam) lam) :
    Tendsto (fun lam => ⨅ y : E d, volume (symmDiff (Ω lam) (translate (unitBall d) y))) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a' ha' => by simp at ha', fun δ hδ => ?_⟩
  by_contra hnot
  have hex : ∀ n : ℕ, ∃ lam : ℝ, (n : ℝ) + 1 ≤ lam ∧
      δ ≤ ⨅ y : E d, volume (symmDiff (Ω lam) (translate (unitBall d) y)) := by
    intro n
    by_contra hn
    apply hnot
    rw [eventually_atTop]
    refine ⟨(n : ℝ) + 1, fun lam hlam => ?_⟩
    by_contra hlt
    exact hn ⟨lam, hlam, not_lt.mp hlt⟩
  let lam : ℕ → ℝ := fun n => (hex n).choose
  have hlam_ge : ∀ n : ℕ, (n : ℝ) + 1 ≤ lam n := fun n => (hex n).choose_spec.1
  have hge_δ : ∀ n, δ ≤ ⨅ y : E d, volume (symmDiff (Ω (lam n)) (translate (unitBall d) y)) :=
    fun n => (hex n).choose_spec.2
  have hlam_pos : ∀ n : ℕ, 0 < lam n := fun n => by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [hlam_ge n]
  have hlam_top : Tendsto lam atTop atTop := tendsto_atTop_of_ge_nat hlam_ge
  let R : ℕ → ℝ := fun n => Real.sqrt (lam n)
  have hR : Tendsto R atTop atTop := tendsto_sqrt_comp hlam_top
  have hRpos : ∀ n, 0 < R n := fun n => Real.sqrt_pos.mpr (hlam_pos n)
  have hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, excess γ (dilate (R n) (Ω (lam n)))
      ≤ (surfaceConst γ d * (perimeter (unitBall d)).toReal + ε) * R n ^ (d - 1) := by
    intro ε hε
    have hε' : 0 < ε / 2 := half_pos hε
    have hasym := Asymptotics.isLittleO_iff.mp (sup_asymptotics (d := d) hd hγ hDG hiso) hε'
    filter_upwards [hlam_top.eventually hasym, hlam_top.eventually (hopt (ε / 2) hε')] with n hn1 hn2
    have hpos : 0 < lam n := hlam_pos n
    have hPpos : 0 < lam n ^ (γ + ((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hpos _
    have hlamγ : 0 < lam n ^ γ := Real.rpow_pos_of_pos hpos _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hPpos.le, abs_le] at hn1
    have hscal := excess_scaling γ hpos (Ω (lam n))
    have hvr : volume.real (Ω (lam n)) = 1 := by simp [Measure.real, hvol (lam n)]
    rw [hvr, mul_one] at hscal
    change rieszMean γ (Ω (lam n)) (lam n) - weylConst γ d * lam n ^ (γ + (d : ℝ) / 2)
      = -(lam n ^ γ * excess γ (dilate (R n) (Ω (lam n)))) at hscal
    have hpow : lam n ^ γ * R n ^ (d - 1) = lam n ^ (γ + ((d : ℝ) - 1) / 2) :=
      rpow_mul_sqrt_pow hpos (by omega)
    have hbound : lam n ^ γ * excess γ (dilate (R n) (Ω (lam n)))
        ≤ lam n ^ γ * ((surfaceConst γ d * (perimeter (unitBall d)).toReal + ε) * R n ^ (d - 1)) := by
      have hrhs : lam n ^ γ * ((surfaceConst γ d * (perimeter (unitBall d)).toReal + ε) * R n ^ (d - 1))
          = surfaceConst γ d * (perimeter (unitBall d)).toReal * lam n ^ (γ + ((d : ℝ) - 1) / 2)
            + ε * lam n ^ (γ + ((d : ℝ) - 1) / 2) := by
        calc lam n ^ γ * ((surfaceConst γ d * (perimeter (unitBall d)).toReal + ε) * R n ^ (d - 1))
            = (surfaceConst γ d * (perimeter (unitBall d)).toReal + ε) * (lam n ^ γ * R n ^ (d - 1)) := by ring
          _ = surfaceConst γ d * (perimeter (unitBall d)).toReal * lam n ^ (γ + ((d : ℝ) - 1) / 2)
              + ε * lam n ^ (γ + ((d : ℝ) - 1) / 2) := by rw [hpow]; ring
      have hhalf : ε / 2 * lam n ^ (γ + ((d : ℝ) - 1) / 2) + ε / 2 * lam n ^ (γ + ((d : ℝ) - 1) / 2)
          = ε * lam n ^ (γ + ((d : ℝ) - 1) / 2) := by ring
      linarith [hn1.1, hn2, hscal, hrhs, hhalf]
    exact le_of_mul_le_mul_left hbound hlamγ
  have hconv := (compactness hd hγ hDG hiso hR hRpos (fun n => hopen (lam n)) (fun n => hvol (lam n)) hlim).1
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hconv).2 δ hδ).exists
  exact not_lt_of_ge (hge_δ n) hn

/-- **Theorem 1.4**, first part: lower semicontinuity of the surface term. -/
theorem lower_semicontinuity [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d)
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {Ω : ℕ → Set (E d)} (hopen : ∀ n, IsOpen (Ω n))
    (hne : ∀ n, (Ω n).Nonempty) {C₀ : ℝ} (hvol : ∀ n, volume (Ω n) ≤ ENNReal.ofReal C₀) {A : Set (E d)}
    (hA : MeasurableSet A) (hconv : TendstoL1loc Ω A) :
    limsup (fun n => ((lam n ^ (-γ - (d - 1) / 2) *
        (rieszMean γ (Ω n) (lam n) - weylConst γ d * lam n ^ (γ + d / 2) * volume.real (Ω n)) : ℝ) : EReal)) atTop
      ≤ -((surfaceConst γ d : EReal) * (perimeter A : EReal)) := by
  let f : ℕ → ℝ := fun n => lam n ^ (-γ - ((d : ℝ) - 1) / 2) *
    (rieszMean γ (Ω n) (lam n) - weylConst γ d * lam n ^ (γ + (d : ℝ) / 2) * volume.real (Ω n))
  change limsup (fun n => (f n : EReal)) atTop ≤ -((surfaceConst γ d : EReal) * (perimeter A : EReal))
  by_contra hnot
  have hlt : -((surfaceConst γ d : EReal) * (perimeter A : EReal)) < limsup (fun n => (f n : EReal)) atTop :=
    not_le.mp hnot
  obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hfreq : ∃ᶠ n in atTop, (x : EReal) < (f n : EReal) := by
    by_contra h
    have hev : ∀ᶠ n in atTop, (f n : EReal) ≤ (x : EReal) :=
      (Filter.not_frequently.mp h).mono fun _ hn => not_lt.mp hn
    have hle : limsup (fun n => (f n : EReal)) atTop ≤ (x : EReal) := by
      rw [Filter.limsup_eq]
      exact sInf_le hev
    exact not_lt_of_ge hle hx2
  have hfreq' : ∃ᶠ n in atTop, (x : EReal) < (f n : EReal) ∧ 1 ≤ lam n :=
    hfreq.and_eventually (hlam.eventually (eventually_ge_atTop 1))
  have hfreq'' := Filter.frequently_atTop.mp hfreq'
  let next : ℕ → ℕ := fun m => (hfreq'' m).choose
  have hnext_ge : ∀ m, m ≤ next m := fun m => (hfreq'' m).choose_spec.1
  have hnext_P : ∀ m, (x : EReal) < (f (next m) : EReal) ∧ 1 ≤ lam (next m) :=
    fun m => (hfreq'' m).choose_spec.2
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (hnext_ge (φ n + 1))
  have hφ_P : ∀ n, (x : EReal) < (f (φ n) : EReal) ∧ 1 ≤ lam (φ n) := by
    intro n
    cases n with
    | zero => exact hnext_P 0
    | succ k => exact hnext_P (φ k + 1)
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  let R : ℕ → ℝ := fun n => Real.sqrt (lam (φ n))
  have hR : Tendsto R atTop atTop := tendsto_sqrt_comp (hlam.comp hφ_top)
  have hRpos : ∀ n, 0 < R n := fun n => Real.sqrt_pos.mpr (by linarith [(hφ_P n).2])
  let En : ℕ → Set (E d) := fun n => Ω (φ n)
  have hM : ∀ n, excess γ (dilate (R n) (En n)) ≤ (-x) * R n ^ (d - 1) := by
    intro n
    have hpos : 0 < lam (φ n) := by linarith [(hφ_P n).2]
    have hfx : x < f (φ n) := EReal.coe_lt_coe_iff.mp (hφ_P n).1
    have hscal := excess_scaling γ hpos (Ω (φ n))
    have hfeq : f (φ n) = -((R n ^ (d - 1))⁻¹ * excess γ (dilate (R n) (En n))) := by
      dsimp only [f, En, R]
      rw [hscal]
      have hmul := rpow_neg_mul_rpow (d := d) (γ := γ) hpos (by omega)
      calc lam (φ n) ^ (-γ - ((d : ℝ) - 1) / 2) *
            -(lam (φ n) ^ γ * excess γ (dilate (Real.sqrt (lam (φ n))) (Ω (φ n))))
          = -((lam (φ n) ^ (-γ - ((d : ℝ) - 1) / 2) * lam (φ n) ^ γ) *
              excess γ (dilate (Real.sqrt (lam (φ n))) (Ω (φ n)))) := by ring
        _ = -((Real.sqrt (lam (φ n)) ^ (d - 1))⁻¹ *
              excess γ (dilate (Real.sqrt (lam (φ n))) (Ω (φ n)))) := by rw [hmul]
    have hpow_pos : 0 < R n ^ (d - 1) := pow_pos (hRpos n) _
    calc excess γ (dilate (R n) (En n))
        = R n ^ (d - 1) * ((R n ^ (d - 1))⁻¹ * excess γ (dilate (R n) (En n))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul]
      _ ≤ R n ^ (d - 1) * (-x) := mul_le_mul_of_nonneg_left (by linarith) hpow_pos.le
      _ = (-x) * R n ^ (d - 1) := mul_comm _ _
  let y : Fin 1 → ℕ → E d := fun _ _ => 0
  have hy : ∀ k l : Fin 1, k ≠ l → Tendsto (fun n => ‖y k n - y l n‖) atTop atTop :=
    fun k l hkl => absurd (Subsingleton.elim k l) hkl
  have hconv' : ∀ k : Fin 1, TendstoL1loc (fun n => translate (En n) (-(y k n))) A := by
    intro k r
    have htr : (fun n => volume (symmDiff (translate (En n) (-(y k n))) A ∩ Metric.ball 0 r)) =
        (fun n => volume (symmDiff (Ω n) A ∩ Metric.ball 0 r)) ∘ φ := by
      funext n
      simp only [Function.comp_apply]
      have h1 : translate (En n) (-(y k n)) = Ω (φ n) := by
        ext z
        simp [translate, En, y]
      rw [h1]
    rw [htr]
    exact (hconv r).comp hφ_top
  obtain ⟨hper_fin, hper_le⟩ := profiles_core hd hγ hDG hR hRpos (fun n => hopen (φ n))
    (fun n => hne (φ n)) (fun n => hvol (φ n)) hM y hy (fun _ => A) (fun _ => hA) hconv'
  have hper_ne_top : perimeter A ≠ ⊤ := hper_fin 0
  have hper_le' : surfaceConst γ d * (perimeter A).toReal ≤ -x := by
    simpa using hper_le
  have hper_coe : ((perimeter A).toReal : EReal) = (perimeter A : EReal) := by
    first
    | exact EReal.coe_ennreal_toReal hper_ne_top
    | exact (EReal.coe_ennreal_toReal hper_ne_top).symm
    | exact EReal.coe_ennreal_toReal _ hper_ne_top
    | exact (EReal.coe_ennreal_toReal _ hper_ne_top).symm
    | (rw [← ENNReal.coe_toNNReal hper_ne_top, ENNReal.coe_toReal]; rfl)
  rw [← hper_coe, ← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_lt_coe_iff] at hx1
  linarith

end OptimalBalls

end
