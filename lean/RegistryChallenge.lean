-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Optimal shapes for Riesz means of Dirichlet eigenvalues: the statements

The four main theorems and Proposition 4.1 of the paper "Fixed-Volume Shapes Minimizing the Sum of the First N
Dirichlet Eigenvalues Converge to a Ball as N Grows", with open proofs, at the end of the file, and before them all definitions and the four results of
others that are assumed. The library `OptimalBalls` proves the theorems. Momentum variables: the paper integrates over `p` with the measure
`dp / (2π)^d`. Here `p = 2πξ`, and `ξ` has the usual Lebesgue measure, so `p² = kin ξ = (2π‖ξ‖)²`.
The paper singles out the last coordinate `x_d`; here it is the coordinate with index `0`.
The comments describe the definitions in the range of the theorems: `d ≥ 2`, `γ ≥ 1`, `lam > 0`, open sets of finite
measure, functions for which the integrals exist. Outside of it an integral, a sum, a supremum or an infimum that does not
exist has the value `0` in Lean.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace OptimalBalls

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

section Calculus

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative `∂_i u (x)`. -/
def pd (i : Fin d) (u : E d → F) (x : E d) : F := fderiv ℝ u x (EuclideanSpace.single i 1)

/-- `|∇u(x)|² = ∑_i |∂_i u(x)|²`. -/
def gradSq (u : E d → F) (x : E d) : ℝ := ∑ i, ‖pd i u x‖ ^ 2

/-- `∫ |u|²`. -/
def mass (u : E d → F) : ℝ := ∫ x, ‖u x‖ ^ 2

/-- `∫ |∇u|²`. -/
def energy (u : E d → F) : ℝ := ∫ x, gradSq u x

end Calculus

/-- The `L²` inner product `∫ conj(u) h`. -/
def ip {d : ℕ} (u h : E d → ℂ) : ℂ := ∫ x, (starRingEnd ℂ) (u x) * h x

/-- `C_c^∞(Ω; ℂ)`: smooth functions with compact support inside `Ω`. -/
def testFunctions {d : ℕ} (Ω : Set (E d)) : Submodule ℂ (E d → ℂ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω}
  zero_mem' := by
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    simp [tsupport]
  add_mem' := by
    rintro u v ⟨hu, hu', hu''⟩ ⟨hv, hv', hv''⟩
    exact ⟨hu.add hv, hu'.add hv', (tsupport_add u v).trans (union_subset hu'' hv'')⟩
  smul_mem' := by
    rintro c u ⟨hu, hu', hu''⟩
    refine ⟨contDiff_const.smul hu, hu'.smul_left (f := fun _ => c), ?_⟩
    exact (tsupport_smul_subset_right (fun _ => c) u).trans hu''

/-- The `(k+1)`-st eigenvalue of the Dirichlet Laplacian on the open set `Ω`, by the min-max principle on the form
core `C_c^∞(Ω)`: the infimum of all `m` for which there is a `(k+1)`-dimensional space of test functions `u` with
`∫|∇u|² ≤ m ∫|u|²`. For a nonempty open set `Ω` of finite measure in dimension `d ≥ 1` this is the paper's
`λ_{k+1}(Ω)`, with multiplicities. -/
def dirichletEigenvalue {d : ℕ} (Ω : Set (E d)) (k : ℕ) : ℝ :=
  sInf {m : ℝ | ∃ V : Submodule ℂ (E d → ℂ), V ≤ testFunctions Ω ∧ Module.finrank ℂ V = k + 1 ∧
    ∀ u ∈ V, energy u ≤ m * mass u}

open Classical in
/-- The Riesz mean `S_γ(Ω,lam) = ∑_{k ≥ 0} (lam - λ_{k+1}(Ω))_+^γ` of a nonempty open set of finite measure. The empty
set has no eigenvalues, so its Riesz mean is `0`. -/
def rieszMean {d : ℕ} (γ : ℝ) (Ω : Set (E d)) (lam : ℝ) : ℝ :=
  if Ω = ∅ then 0 else ∑' k : ℕ, (max (lam - dirichletEigenvalue Ω k) 0) ^ γ

/-- `λ_1(Ω) + ... + λ_j(Ω)`. -/
def eigenvalueSum {d : ℕ} (Ω : Set (E d)) (j : ℕ) : ℝ := ∑ k ∈ Finset.range j, dirichletEigenvalue Ω k

/-- `p²` for the momentum `p = 2πξ`. -/
def kin {d : ℕ} (ξ : E d) : ℝ := (2 * Real.pi * ‖ξ‖) ^ 2

/-- `L_{γ,d} = ∫ (1 - p²)_+^γ dp/(2π)^d`. -/
def weylConst (γ : ℝ) (d : ℕ) : ℝ := ∫ ξ : E d, (max (1 - kin ξ) 0) ^ γ

/-- `ρ_θ = ∫ 1(p² < θ) dp/(2π)^d`, the density of the free Fermi sea at energy `θ`. -/
def seaDensity (d : ℕ) (θ : ℝ) : ℝ := volume.real {ξ : E d | kin ξ < θ}

/-- `t_θ = ∫ p² 1(p² < θ) dp/(2π)^d`, the density of the kinetic energy of the free Fermi sea. -/
def seaKinetic (d : ℕ) (θ : ℝ) : ℝ := ∫ ξ in {ξ : E d | kin ξ < θ}, kin ξ

/-- `L_θ = ∫ (θ - p²)_+ dp/(2π)^d`. -/
def seaEnergy (d : ℕ) (θ : ℝ) : ℝ := ∫ ξ : E d, max (θ - kin ξ) 0

/-- `K_d = d/(d+2) ρ_1^{-2/d}`. -/
def sumConst (d : ℕ) : ℝ := (d : ℝ) / (d + 2) * seaDensity d 1 ^ (-(2 : ℝ) / d)

/-- The divergence of a vector field. -/
def divergence {d : ℕ} (φ : E d → E d) (x : E d) : ℝ := ∑ i, pd i φ x i

/-- De Giorgi's perimeter, `sup ∫_A div φ` over `C^1` vector fields with compact support and `|φ| ≤ 1`. -/
def perimeter {d : ℕ} (A : Set (E d)) : ℝ≥0∞ :=
  ⨆ φ : {φ : E d → E d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1},
    ENNReal.ofReal (∫ x in A, divergence φ.1 x)

/-- The radius of the ball of volume one. -/
def unitRadius (d : ℕ) : ℝ := volume.real (Metric.ball (0 : E d) 1) ^ (-(1 : ℝ) / d)

/-- The ball `B` with center `0` and volume `1`. -/
def unitBall (d : ℕ) : Set (E d) := Metric.ball 0 (unitRadius d)

/-- The translate `A + y`. -/
def translate {d : ℕ} (A : Set (E d)) (y : E d) : Set (E d) := {x | x - y ∈ A}

/-- The dilation `R A`, for `R > 0`. -/
def dilate {d : ℕ} (R : ℝ) (A : Set (E d)) : Set (E d) := {x | R⁻¹ • x ∈ A}

/-- `𝒳_γ(Ω) = L_{γ,d}|Ω| - S_γ(Ω,1)`, the excess. -/
def excess {d : ℕ} (γ : ℝ) (Ω : Set (E d)) : ℝ := weylConst γ d * volume.real Ω - rieszMean γ Ω 1

/-- The measure `m_γ` on `(0,1]` for `γ ≥ 1`: the point mass at `1` if `γ = 1`, and `γ(γ-1)(1-θ)^{γ-2} dθ` on `(0,1)`
if `γ > 1`. -/
def rieszMeasure (γ : ℝ) : Measure ℝ :=
  if γ = 1 then Measure.dirac 1
  else (volume.restrict (Ioo 0 1)).withDensity fun θ => ENNReal.ofReal (γ * (γ - 1) * (1 - θ) ^ (γ - 2))

/-- The supremum of `S_γ(Ω,lam)` over all open sets of volume one. -/
def supRiesz (d : ℕ) (γ lam : ℝ) : ℝ :=
  sSup {s | ∃ Ω : Set (E d), IsOpen Ω ∧ volume Ω = 1 ∧ s = rieszMean γ Ω lam}

/-- `M_j`, the infimum of `λ_1 + ... + λ_j` over all open sets of volume one. -/
def infSum (d : ℕ) (j : ℕ) : ℝ :=
  sInf {s | ∃ Ω : Set (E d), IsOpen Ω ∧ volume Ω = 1 ∧ s = eigenvalueSum Ω j}

/-- Convergence of `1_{Ω_n}` to `1_A` in `L¹_loc`. -/
def TendstoL1loc {d : ℕ} (Ω : ℕ → Set (E d)) (A : Set (E d)) : Prop :=
  ∀ r : ℝ, Tendsto (fun n => volume (symmDiff (Ω n) A ∩ Metric.ball 0 r)) atTop (𝓝 0)

/-! ### Cells -/

/-- The half space `{x_0 < 0}`. -/
def halfSpace (d : ℕ) [NeZero d] : Set (E d) := {x | x 0 < 0}

/-- The cube `(-S,S)^d`. -/
def cube (d : ℕ) (S : ℝ) : Set (E d) := {x | ∀ i, |x i| < S}

/-- A smooth wall profile: `0` for `s ≥ -1/2` and `1` for `s ≤ -1`. -/
def wall (s : ℝ) : ℝ := Real.smoothTransition (-2 * s - 1)

/-- A cell of size `S ≥ 1`: an open set `O` that is the half space outside of a compact part `K` of the cube
`(-S,S)^d`, a smooth function `ψ` with `0 ≤ ψ ≤ 1` and closed support in `O` that is the wall profile outside of `K`,
and finitely many smooth functions `G_l` with closed support in `O ∩ K`, the `l`-th one occupied at the energies in the
measurable set `occ l`. For each `θ` in `(0,1]` the operator `Γ'_θ = ∑_l |G_l⟩⟨G_l|`, summed over the `l` with
`θ ∈ occ l`, satisfies `0 ≤ Γ'_θ ≤ 1 - ψ²`. The `G_l` need not be orthogonal or normalized.
The paper uses the wall profile `min(1, (-x_d)_+)`, Lipschitz functions and operators of infinite rank. Lean does not
compare the two infima of the energy per area. They are the same number, because both satisfy Theorem 1.2 (i), which
determines it. -/
structure Cell (d : ℕ) [NeZero d] where
  /-- half of the side -/
  S : ℝ
  one_le : 1 ≤ S
  /-- the open set -/
  O : Set (E d)
  isOpen_O : IsOpen O
  /-- the compact part where the cell differs from the flat wall -/
  K : Set (E d)
  isCompact_K : IsCompact K
  K_subset : K ⊆ cube d S
  /-- the amplitude of the Fermi sea -/
  ψ : E d → ℝ
  smooth_ψ : ContDiff ℝ ∞ ψ
  nonneg_ψ : ∀ x, 0 ≤ ψ x
  le_one_ψ : ∀ x, ψ x ≤ 1
  tsupport_ψ : tsupport ψ ⊆ O
  O_eq : ∀ x, x ∉ K → (x ∈ O ↔ x ∈ halfSpace d)
  ψ_eq : ∀ x, x ∉ K → ψ x = wall (x 0)
  /-- the number of additional states -/
  n : ℕ
  /-- the additional states -/
  G : Fin n → E d → ℂ
  smooth_G : ∀ l, ContDiff ℝ ∞ (G l)
  tsupport_G : ∀ l, tsupport (G l) ⊆ O ∩ K
  /-- the energies at which the `l`-th state is occupied -/
  occ : Fin n → Set ℝ
  measurable_occ : ∀ l, MeasurableSet (occ l)
  dom : ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ h : E d → ℂ, MemLp h 2 →
    ∑ l, (occ l).indicator (fun _ => ‖ip (G l) h‖ ^ 2) θ ≤ ∫ x, (1 - ψ x ^ 2) * ‖h x‖ ^ 2

namespace Cell

variable {d : ℕ} [NeZero d] (c : Cell d)

/-- The energy of the sea `ψ F_θ ψ` in the cube, counted from the free Fermi sea in the open set `O`:
`∫_{Q_S} (ρ_θ |∇ψ|² + L_θ (1_O - ψ²))`. -/
def sea (θ : ℝ) : ℝ :=
  ∫ x in cube d c.S, (seaDensity d θ * gradSq c.ψ x + seaEnergy d θ * (c.O.indicator 1 x - c.ψ x ^ 2))

/-- The energy of the additional states, `∫ (t' - θ ρ')`. -/
def states (θ : ℝ) : ℝ :=
  ∑ l, (c.occ l).indicator (fun θ => energy (c.G l) - θ * mass (c.G l)) θ

/-- The energy `Σ` of the cell: the sum of both energies, integrated over `θ` with the measure `m_γ`. -/
def cellEnergy (γ : ℝ) : ℝ := ∫ θ, (c.sea θ + c.states θ) ∂(rieszMeasure γ)

end Cell

/-- The surface constant `s_{γ,d}`: the infimum of the energy per area over all cells. For `d ≥ 2` and `γ ≥ 1` the library
proves that it is positive. -/
def surfaceConst (γ : ℝ) (d : ℕ) [NeZero d] : ℝ :=
  sInf (range fun c : Cell d => c.cellEnergy γ / (2 * c.S) ^ (d - 1))

/-! ### Cubes in general position -/

/-- The open cube with center `x`, half side `r` and the axes `U e_i`. -/
def cubeAt {d : ℕ} (x : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) : Set (E d) := {y | U.symm (y - x) ∈ cube d r}

/-- The half space `{y | (y - x)·U e_0 < 0}`. -/
def halfAt {d : ℕ} [NeZero d] (x : E d) (U : E d ≃ₗᵢ[ℝ] E d) : Set (E d) := {y | U.symm (y - x) ∈ halfSpace d}

/-! ### Results of others that are used as hypotheses -/

/-- De Giorgi's structure theorem. A measurable set `A` of finite perimeter has a finite perimeter measure `β`
of total mass `Per(A)`. At `β`-almost every point `x` there is an outer normal `U e_0` such that, as `r → 0`,
`A` is close to the half space in the cubes at `x` with an axis `U e_0`, the measure of these cubes is
`(2r)^{d-1}(1 + o(1))`, and the measure of balls is `O(r^{d-1})`. -/
def DeGiorgiStructure (d : ℕ) [NeZero d] : Prop :=
  ∀ A : Set (E d), MeasurableSet A → perimeter A ≠ ⊤ →
    ∃ β : Measure (E d), IsFiniteMeasure β ∧ β univ = perimeter A ∧
      ∀ᵐ x ∂β, ∃ U : E d ≃ₗᵢ[ℝ] E d,
        Tendsto (fun r : ℝ => volume.real (cubeAt x U r ∩ symmDiff A (halfAt x U)) / r ^ d) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun r : ℝ => β.real (cubeAt x U r) / (2 * r) ^ (d - 1)) (𝓝[>] 0) (𝓝 1) ∧
        ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), β.real (Metric.closedBall x r) ≤ C * r ^ (d - 1)

/-- The isoperimetric inequality of De Giorgi with its case of equality, used for `d ≥ 2`: every measurable set `A` of
finite volume has `Per(A) ≥ Per(B)|A|^{1-1/d}`, and a set of volume one with the perimeter of the ball `B` is a translate
of `B`, up to a set of measure zero. -/
def IsoperimetricInequality (d : ℕ) : Prop :=
  (∀ A : Set (E d), MeasurableSet A → volume A ≠ ⊤ →
    perimeter (unitBall d) * volume A ^ (1 - 1 / (d : ℝ)) ≤ perimeter A) ∧
  ∀ A : Set (E d), MeasurableSet A → volume A = 1 → perimeter A = perimeter (unitBall d) →
    ∃ y : E d, volume (symmDiff A (translate (unitBall d) y)) = 0

/-- Smooth functions on `ℝ^n` with compact support and values in the Hilbert space `H`. -/
def vecTestFunctions (n : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Submodule ℂ (E n → H) where
  carrier := {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨hu.add hv, hu'.add hv'⟩
  smul_mem' := by
    rintro c u ⟨hu, hu'⟩
    exact ⟨contDiff_const.smul hu, hu'.smul_left (f := fun _ => c)⟩

/-- The `(k+1)`-st min-max value of the operator `-Δ ⊗ 1 - W(x)` in `L²(ℝ^n; H)`, where
`W(x) = ∑_i w_i(x) |e_i(x)⟩⟨e_i(x)|`. -/
def schrodingerValue {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℕ}
    (w : Fin m → E n → ℝ) (e : Fin m → E n → H) (k : ℕ) : ℝ :=
  sInf {μ : ℝ | ∃ V : Submodule ℂ (E n → H), V ≤ vecTestFunctions n H ∧ Module.finrank ℂ V = k + 1 ∧
    ∀ u ∈ V, energy u - ∫ x, ∑ i, w i x * ‖inner ℂ (e i x) (u x)‖ ^ 2 ≤ μ * mass u}

/-- The Lieb-Thirring inequality of Laptev and Weidl with the classical constant, Theorem 3.1 of "Sharp Lieb-Thirring
inequalities in high dimensions", for `γ ≥ 3/2`: `Tr (-Δ ⊗ 1 - W)_-^γ ≤ L_{γ,n} ∫ Tr W(x)^{γ+n/2} dx`. It is only stated
for bounded measurable potentials `W ≥ 0` of finite rank with bounded support. The negative eigenvalues are the negative min-max
values, and `w_i(x)` are the eigenvalues of `W(x)`. -/
def LaptevWeidl (γ : ℝ) (n : ℕ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [Nontrivial H] (m : ℕ) (w : Fin m → E n → ℝ) (e : Fin m → E n → H),
    (∀ i, Measurable (w i)) → (∀ i, StronglyMeasurable (e i)) → (∀ i x, 0 ≤ w i x) →
    (∃ C : ℝ, ∀ i x, w i x ≤ C) → (∃ r : ℝ, ∀ i x, r < ‖x‖ → w i x = 0) → (∀ x, Orthonormal ℂ fun i => e i x) →
    Summable (fun k : ℕ => (max (-schrodingerValue w e k) 0) ^ γ) ∧
    ∑' k : ℕ, (max (-schrodingerValue w e k) 0) ^ γ
      ≤ weylConst γ n * ∫ x : E n, ∑ i, w i x ^ (γ + (n : ℝ) / 2)

/-- The two-term asymptotics of Frank and Larson, only for the ball `B` of volume one, used for `d ≥ 2` and `γ ≥ 1`:
`S_γ(B,lam) = L_{γ,d} lam^{γ+d/2} - (1/4) L_{γ,d-1} |∂B| lam^{γ+(d-1)/2} + o(lam^{γ+(d-1)/2})`. The surface area `|∂B|` is
`d / (radius)`. -/
def FrankLarsonBall (γ : ℝ) (d : ℕ) : Prop :=
  (fun lam : ℝ => rieszMean γ (unitBall d) lam - weylConst γ d * lam ^ (γ + (d : ℝ) / 2)
      + 1 / 4 * weylConst γ (d - 1) * lam ^ (γ + ((d : ℝ) - 1) / 2) * ((d : ℝ) / unitRadius d))
    =o[atTop] fun lam : ℝ => lam ^ (γ + ((d : ℝ) - 1) / 2)

/-! ### The compared theorems -/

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
        (sumConst d * (j : ℝ) ^ (1 + 2 / (d : ℝ)) + c * (j : ℝ) ^ (1 + 1 / (d : ℝ))) ≤ eigenvalueSum Ω j) := by
  sorry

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
    (3 / 2 ≤ γ → FrankLarsonBall γ d → LaptevWeidl γ (d - 1) → surfaceConst γ d = 1 / 4 * weylConst γ (d - 1)) := by
  sorry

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
      Tendsto (fun j => ⨅ y : E d, volume (symmDiff (Ω j) (translate (unitBall d) y))) atTop (𝓝 0) := by
  sorry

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
        ≤ -(((1 / 4 * weylConst γ (d - 1) : ℝ) : EReal) * (perimeter Ω : EReal))) := by
  sorry

/-- **Proposition 4.1**. Let `d ≥ 2`, `γ ≥ 1`, `R_n → ∞`, let `E_n` be open sets of bounded volume and `A` a measurable set
with `1_{E_n} → 1_A` in `L¹_loc`. Then `s_{γ,d} Per(A) ≤ liminf R_n^{-(d-1)} 𝒳_γ(R_n E_n)`, in the extended reals, where
`𝒳_γ` is the excess.
Assumed: De Giorgi's structure theorem. -/
theorem proposition_4_1 [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {En : ℕ → Set (E d)} (hopen : ∀ n, IsOpen (En n))
    {C₀ : ℝ} (hvol : ∀ n, volume (En n) ≤ ENNReal.ofReal C₀) {A : Set (E d)} (hA : MeasurableSet A)
    (hconv : TendstoL1loc En A) :
    (surfaceConst γ d : EReal) * (perimeter A : EReal)
      ≤ liminf (fun n => ((excess γ (dilate (R n) (En n)) / R n ^ (d - 1) : ℝ) : EReal)) atTop := by
  sorry

end OptimalBalls

end
