-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.SumThm
public import OptimalBalls.FlatConst

/-! # The main theorems with the numbers of the paper -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- **Theorem 1.1** (remainder for all open sets). For `d ≥ 2` and `γ ≥ 1` there is `c > 0` such that the inequality of
Berezin, Li and Yau holds with the remainder `c lam^γ min(X, X^{1-1/d})`, `X = lam^{d/2} |Ω|`, for all nonempty open sets
`Ω` of finite measure and all `lam > 0`, and the sum of the first `j` Dirichlet eigenvalues is at least
`|Ω|^{-2/d} (K_d j^{1+2/d} + c j^{1+1/d})` for all `j ≥ 1`. No result of others is assumed. -/
theorem theorem_1_1 {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) : ∃ c : ℝ, 0 < c ∧
    ∀ Ω : Set (E d), IsOpen Ω → Ω.Nonempty → volume Ω ≠ ⊤ →
      (∀ lam : ℝ, 0 < lam → rieszMean γ Ω lam ≤ weylConst γ d * lam ^ (γ + (d : ℝ) / 2) * volume.real Ω
        - c * lam ^ γ * min (lam ^ ((d : ℝ) / 2) * volume.real Ω)
            ((lam ^ ((d : ℝ) / 2) * volume.real Ω) ^ (1 - 1 / (d : ℝ)))) ∧
      (∀ j : ℕ, 1 ≤ j → volume.real Ω ^ (-(2 : ℝ) / d) *
        (sumConst d * (j : ℝ) ^ (1 + 2 / (d : ℝ)) + c * (j : ℝ) ^ (1 + 1 / (d : ℝ))) ≤ eigenvalueSum Ω j) :=
  remainder hd hγ

/-- **Theorem 1.2**. For `d ≥ 2` and `γ ≥ 1` the number `s = surfaceConst γ d` of the cell problem satisfies
`0 < s ≤ L_{γ,d-1}/4` and:
(i) the supremum of `S_γ(Ω,lam)` over all open sets of volume one is
`L_{γ,d} lam^{γ+d/2} - s Per(B) lam^{γ+(d-1)/2} + o(lam^{γ+(d-1)/2})`;
(ii) open sets of volume one that are optimal up to an error `o(lam^{γ+(d-1)/2})` converge to the ball `B` in measure
and up to translations;
(iii) if `γ ≥ 3/2`, then `s = L_{γ,d-1}/4`.
Assumed: De Giorgi's structure theorem and the isoperimetric inequality with its case of equality, for
`s ≤ L_{γ,d-1}/4` and (iii) also the asymptotics of Frank and Larson for the ball `B`, and for (iii) also the inequality
of Laptev and Weidl. -/
theorem theorem_1_2 [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d)
    (hiso : IsoperimetricInequality d) :
    0 < surfaceConst γ d ∧ (FrankLarsonBall γ d → surfaceConst γ d ≤ 1 / 4 * weylConst γ (d - 1)) ∧
    ((fun lam : ℝ => supRiesz d γ lam - (weylConst γ d * lam ^ (γ + (d : ℝ) / 2)
        - surfaceConst γ d * (perimeter (unitBall d)).toReal * lam ^ (γ + ((d : ℝ) - 1) / 2)))
      =o[atTop] fun lam : ℝ => lam ^ (γ + ((d : ℝ) - 1) / 2)) ∧
    (∀ Ω : ℝ → Set (E d), (∀ lam, IsOpen (Ω lam)) → (∀ lam, volume (Ω lam) = 1) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ lam in atTop,
        supRiesz d γ lam - ε * lam ^ (γ + ((d : ℝ) - 1) / 2) ≤ rieszMean γ (Ω lam) lam) →
      Tendsto (fun lam => ⨅ y : E d, volume (symmDiff (Ω lam) (translate (unitBall d) y))) atTop (𝓝 0)) ∧
    (3 / 2 ≤ γ → FrankLarsonBall γ d → LaptevWeidl γ (d - 1) → surfaceConst γ d = 1 / 4 * weylConst γ (d - 1)) :=
  ⟨surfaceConst_pos hd hγ, fun hFL => surfaceConst_le_quarter hd hγ hDG hFL, sup_asymptotics hd hγ hDG hiso,
    fun Ω h1 h2 h3 => nearly_optimal_sets hd hγ hDG hiso Ω h1 h2 h3,
    fun h hFL hLW => surfaceConst_eq hd h hDG hFL hLW⟩

/-- **Theorem 1.3**. For `d ≥ 2` the infimum `M_j` of `λ_1 + ... + λ_j` over all open sets of volume one is
`K_d j^{1+2/d} + s_{1,d} Per(B) (j/ρ_1)^{1+1/d} + o(j^{1+1/d})`, and open sets of volume one that are optimal up to an
error `o(j^{1+1/d})` converge to the ball `B` in measure and up to translations.
Assumed: De Giorgi's structure theorem and the isoperimetric inequality with its case of equality. -/
theorem theorem_1_3 [NeZero d] (hd : 2 ≤ d) (hDG : DeGiorgiStructure d) (hiso : IsoperimetricInequality d) :
    ((fun j : ℕ => infSum d j - (sumConst d * (j : ℝ) ^ (1 + 2 / (d : ℝ))
        + surfaceConst 1 d * (perimeter (unitBall d)).toReal * ((j : ℝ) / seaDensity d 1) ^ (1 + 1 / (d : ℝ))))
      =o[atTop] fun j : ℕ => (j : ℝ) ^ (1 + 1 / (d : ℝ))) ∧
    ∀ Ω : ℕ → Set (E d), (∀ j, IsOpen (Ω j)) → (∀ j, volume (Ω j) = 1) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
        eigenvalueSum (Ω j) j ≤ infSum d j + ε * (j : ℝ) ^ (1 + 1 / (d : ℝ))) →
      Tendsto (fun j => ⨅ y : E d, volume (symmDiff (Ω j) (translate (unitBall d) y))) atTop (𝓝 0) :=
  ⟨infSum_asymptotics hd hDG hiso, fun Ω h1 h2 h3 => nearly_optimal_sums hd hDG hiso Ω h1 h2 h3⟩

/-! ### Empty sets in Theorem 1.4 -/

theorem rieszMean_empty {γ : ℝ} (lam : ℝ) : rieszMean γ (∅ : Set (E d)) lam = 0 := by
  simp [rieszMean]

theorem perimeter_of_null {A : Set (E d)} (hA : volume A = 0) : perimeter A = 0 := by
  unfold perimeter
  have h : (volume : Measure (E d)).restrict A = 0 := Measure.restrict_eq_zero.mpr hA
  simp [h]

/-- The term of Theorem 1.4 is not positive. -/
theorem term_nonpos {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hvol : volume Ω ≠ ⊤) {lam : ℝ}
    (hlam : 0 < lam) : lam ^ (-γ - ((d : ℝ) - 1) / 2) *
      (rieszMean γ Ω lam - weylConst γ d * lam ^ (γ + (d : ℝ) / 2) * volume.real Ω) ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hlam.le _)
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simp [rieszMean_empty]
  · obtain ⟨c, hc, h⟩ := remainder (d := d) hd hγ
    have h1 := (h Ω hΩ hne hvol).1 lam hlam
    have h2 : 0 ≤ c * lam ^ γ * min (lam ^ ((d : ℝ) / 2) * volume.real Ω)
        ((lam ^ ((d : ℝ) / 2) * volume.real Ω) ^ (1 - 1 / (d : ℝ))) := by positivity
    linarith

/-- A limit of sets that are empty again and again is a null set. -/
theorem null_of_frequently_empty {Ω : ℕ → Set (E d)} {A : Set (E d)} (hconv : TendstoL1loc Ω A)
    (h : ∃ᶠ n in atTop, Ω n = ∅) : volume A = 0 := by
  have hnull : ∀ r : ℝ, volume (A ∩ Metric.ball 0 r) = 0 := by
    intro r
    by_contra hne
    have hpos : 0 < volume (A ∩ Metric.ball 0 r) := pos_iff_ne_zero.mpr hne
    have h1 := (hconv r).eventually (gt_mem_nhds hpos)
    obtain ⟨n, hn, hn'⟩ := (h.and_eventually h1).exists
    simp [hn, symmDiff] at hn'
  have hU : A = ⋃ n : ℕ, A ∩ Metric.ball (0 : E d) n := by
    rw [← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
  rw [hU]
  exact measure_iUnion_null fun n => hnull n

/-- Finitely many empty sets in a sequence can be replaced by a ball. -/
theorem exists_nonempty_seq {Ω : ℕ → Set (E d)} {A : Set (E d)} (hopen : ∀ n, IsOpen (Ω n)) {C₀ : ℝ}
    (hvol : ∀ n, volume (Ω n) ≤ ENNReal.ofReal C₀) (hconv : TendstoL1loc Ω A) (h : ∀ᶠ n in atTop, Ω n ≠ ∅) :
    ∃ (Ω' : ℕ → Set (E d)) (C : ℝ), (∀ᶠ n in atTop, Ω' n = Ω n) ∧ (∀ n, IsOpen (Ω' n)) ∧ (∀ n, (Ω' n).Nonempty) ∧
      (∀ n, volume (Ω' n) ≤ ENNReal.ofReal C) ∧ TendstoL1loc Ω' A := by
  classical
  let Ω' : ℕ → Set (E d) := fun n => if Ω n = ∅ then Metric.ball 0 1 else Ω n
  have hev : ∀ᶠ n in atTop, Ω' n = Ω n := h.mono fun n hn => by simp [Ω', hn]
  have hB : volume (Metric.ball (0 : E d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨Ω', max C₀ (volume.real (Metric.ball (0 : E d) 1)), hev, fun n => ?_, fun n => ?_, fun n => ?_,
    fun r => (hconv r).congr' (hev.mono fun n hn => by simp only [hn])⟩
  · by_cases hn : Ω n = ∅ <;> simp [Ω', hn, Metric.isOpen_ball, hopen n]
  · by_cases hn : Ω n = ∅
    · simp only [Ω', hn]
      exact Metric.nonempty_ball.mpr one_pos
    · simp only [Ω', hn]
      exact nonempty_iff_ne_empty.mpr hn
  · by_cases hn : Ω n = ∅
    · rw [show Ω' n = Metric.ball 0 1 by simp [Ω', hn], ← ENNReal.ofReal_toReal hB]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · simp only [Ω', hn]
      exact (hvol n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

theorem lower_semicontinuity_all [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d)
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {Ω : ℕ → Set (E d)} (hopen : ∀ n, IsOpen (Ω n))
    {C₀ : ℝ} (hvol : ∀ n, volume (Ω n) ≤ ENNReal.ofReal C₀) {A : Set (E d)}
    (hA : MeasurableSet A) (hconv : TendstoL1loc Ω A) :
    limsup (fun n => ((lam n ^ (-γ - ((d : ℝ) - 1) / 2) *
        (rieszMean γ (Ω n) (lam n) - weylConst γ d * lam n ^ (γ + (d : ℝ) / 2) * volume.real (Ω n)) : ℝ) : EReal)) atTop
      ≤ -((surfaceConst γ d : EReal) * (perimeter A : EReal)) := by
  by_cases h : ∃ᶠ n in atTop, Ω n = ∅
  · rw [perimeter_of_null (null_of_frequently_empty hconv h)]
    simp only [EReal.coe_ennreal_zero, mul_zero, neg_zero]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hlam.eventually_gt_atTop 0] with n hn
    exact_mod_cast term_nonpos hd hγ (hopen n) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hvol n)) hn
  · rw [not_frequently] at h
    obtain ⟨Ω', C, hev, h1, h2, h3, h4⟩ := exists_nonempty_seq hopen hvol hconv h
    refine le_trans (le_of_eq ?_) (lower_semicontinuity hd hγ hDG hlam h1 h2 h3 hA h4)
    exact limsup_congr (hev.mono fun n hn => by rw [hn])

theorem lower_semicontinuity_weyl_all [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 3 / 2 ≤ γ) (hDG : DeGiorgiStructure d)
    (hLW : LaptevWeidl γ (d - 1)) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hvol : volume Ω ≠ ⊤) :
    limsup (fun lam : ℝ => ((lam ^ (-γ - ((d : ℝ) - 1) / 2) *
        (rieszMean γ Ω lam - weylConst γ d * lam ^ (γ + (d : ℝ) / 2) * volume.real Ω) : ℝ) : EReal)) atTop
      ≤ -(((1 / 4 * weylConst γ (d - 1) : ℝ) : EReal) * (perimeter Ω : EReal)) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · rw [perimeter_of_null (measure_empty)]
    simp only [EReal.coe_ennreal_zero, mul_zero, neg_zero]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop 0] with lam hlam
    exact_mod_cast term_nonpos hd (by linarith) isOpen_empty (by simp) hlam
  · exact lower_semicontinuity_weyl hd hγ hDG hLW hΩ hne hvol

/-- **Theorem 1.4**. Let `d ≥ 2`, `γ ≥ 1`, `lam_n → ∞`, let `Ω_n` be open sets of bounded volume and `A` a measurable set with
`1_{Ω_n} → 1_A` in `L¹_loc`. Then
`limsup lam_n^{-γ-(d-1)/2} (S_γ(Ω_n,lam_n) - L_{γ,d} lam_n^{γ+d/2} |Ω_n|) ≤ -s_{γ,d} Per(A)`, where the right side is `-∞`
if the perimeter is infinite. For every open set `Ω` of finite measure and `γ ≥ 3/2` the same holds as
`lam → ∞` with the constant `L_{γ,d-1}/4`.
Assumed: De Giorgi's structure theorem, and for the second part the inequality of Laptev and Weidl. -/
theorem theorem_1_4 [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d) :
    (∀ (lam : ℕ → ℝ) (Ω : ℕ → Set (E d)) (C₀ : ℝ) (A : Set (E d)), Tendsto lam atTop atTop →
      (∀ n, IsOpen (Ω n)) → (∀ n, volume (Ω n) ≤ ENNReal.ofReal C₀) → MeasurableSet A →
      TendstoL1loc Ω A →
      limsup (fun n => ((lam n ^ (-γ - ((d : ℝ) - 1) / 2) *
          (rieszMean γ (Ω n) (lam n) - weylConst γ d * lam n ^ (γ + (d : ℝ) / 2) * volume.real (Ω n)) : ℝ) : EReal)) atTop
        ≤ -((surfaceConst γ d : EReal) * (perimeter A : EReal))) ∧
    (3 / 2 ≤ γ → LaptevWeidl γ (d - 1) → ∀ Ω : Set (E d), IsOpen Ω → volume Ω ≠ ⊤ →
      limsup (fun lam : ℝ => ((lam ^ (-γ - ((d : ℝ) - 1) / 2) *
          (rieszMean γ Ω lam - weylConst γ d * lam ^ (γ + (d : ℝ) / 2) * volume.real Ω) : ℝ) : EReal)) atTop
        ≤ -(((1 / 4 * weylConst γ (d - 1) : ℝ) : EReal) * (perimeter Ω : EReal))) :=
  ⟨fun _ _ _ _ h1 h2 h3 h4 h5 => lower_semicontinuity_all hd hγ hDG h1 h2 h3 h4 h5,
    fun h hLW _ h1 h2 => lower_semicontinuity_weyl_all hd h hDG hLW h1 h2⟩

end OptimalBalls

end
