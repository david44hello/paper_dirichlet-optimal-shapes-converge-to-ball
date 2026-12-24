-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Defs

/-! # The Riesz mean as a series, for all sets -/

@[expose] public section

open Set

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-! ### The empty set -/

theorem testFunctions_empty_le {V : Submodule ℂ (E d → ℂ)} (hV : V ≤ testFunctions (∅ : Set (E d))) : V = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have h := (hV hu).2.2
  have h0 : tsupport u = ∅ := subset_empty_iff.mp h
  exact tsupport_eq_empty_iff.mp h0

theorem eigenvalue_empty (k : ℕ) : dirichletEigenvalue (∅ : Set (E d)) k = 0 := by
  have h : {m : ℝ | ∃ V : Submodule ℂ (E d → ℂ), V ≤ testFunctions (∅ : Set (E d)) ∧ Module.finrank ℂ V = k + 1 ∧
      ∀ u ∈ V, energy u ≤ m * mass u} = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro m ⟨V, hV, hdim, -⟩
    rw [testFunctions_empty_le hV, finrank_bot] at hdim
    omega
  unfold dirichletEigenvalue
  rw [h, Real.sInf_empty]

/-- The series gives the Riesz mean of the empty set, too: all its terms are equal, so in Lean it has the value `0`. -/
theorem rieszMean_eq_tsum (γ : ℝ) (Ω : Set (E d)) (lam : ℝ) :
    rieszMean γ Ω lam = ∑' k : ℕ, (max (lam - dirichletEigenvalue Ω k) 0) ^ γ := by
  unfold rieszMean
  split_ifs with h
  · subst h
    simp only [eigenvalue_empty]
    rw [tsum_const]
    simp
  · rfl

end OptimalBalls

end
