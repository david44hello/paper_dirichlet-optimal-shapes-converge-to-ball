-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Bessel

/-! # The density of the excess: definitions -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- `g_{θ,+}(p) = ((p² - θ)_+)^{1/2}`. -/
def gPlus (θ : ℝ) (ξ : E d) : ℝ := Real.sqrt (max (kin ξ - θ) 0)

/-- `g_{θ,-}(p) = ((θ - p²)_+)^{1/2}`. -/
def gMinus (θ : ℝ) (ξ : E d) : ℝ := Real.sqrt (max (θ - kin ξ) 0)

/-- The operator with symbol `g`, applied to `u`. -/
def filt (g : E d → ℝ) (u : E d → ℂ) (x : E d) : ℂ := 𝓕⁻ (fun ξ => (g ξ : ℂ) * 𝓕 u ξ) x

/-- The density `𝒟_θ(x)` of the excess for the family `G`:
`(g_+ Γ g_+)(x,x) + (g_- (1_Ω - Γ) g_-)(x,x)`. -/
def locDens (θ : ℝ) (Ω : Set (E d)) {ι : Type} [Fintype ι] (G : ι → E d → ℂ) (x : E d) : ℝ :=
  ∑ l, ‖filt (gPlus θ) (G l) x‖ ^ 2
    + ((∫ y in Ω, ‖𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ)) (x - y)‖ ^ 2) - ∑ l, ‖filt (gMinus θ) (G l) x‖ ^ 2)

/-- The density `ρ = ∑ |G_l|²`. -/
def dens {ι : Type} [Fintype ι] (G : ι → E d → ℂ) (x : E d) : ℝ := ∑ l, ‖G l x‖ ^ 2

/-- The density `t = ∑ |∇G_l|²`. -/
def kinDens {ι : Type} [Fintype ι] (G : ι → E d → ℂ) (x : E d) : ℝ := ∑ l, gradSq (G l) x

/-- The local energy `ℬ_θ(f) = ∫ (f (t - θρ + L_θ 1_Ω) + ½ ∇f·∇ρ)`. -/
def localEnergy (θ : ℝ) (Ω : Set (E d)) {ι : Type} [Fintype ι] (G : ι → E d → ℂ) (f : E d → ℝ) : ℝ :=
  ∫ x, (f x * (kinDens G x - θ * dens G x + seaEnergy d θ * Ω.indicator 1 x)
    + 1 / 2 * ∑ i, pd i f x * pd i (dens G) x)

/-- The weight `min(q²,1)(1 + log(1/min(|q|,1)) + q²)` of the paper, with `|q| = 2π‖q‖`. -/
def qWeight (q : E d) : ℝ :=
  min (kin q) 1 * (1 + Real.log (1 / min (2 * Real.pi * ‖q‖) 1) + kin q)

/-- `Tr Γ + Tr(-Δ)Γ + |Ω|`, the size of the system. -/
def size (Ω : Set (E d)) {ι : Type} [Fintype ι] (G : ι → E d → ℂ) : ℝ :=
  volume.real Ω + ∑ l, (mass (G l) + energy (G l))

end OptimalBalls

end
