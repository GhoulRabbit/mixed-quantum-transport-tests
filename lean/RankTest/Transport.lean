import RankTest.Expansion
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The sufficient direction for the centred transport functional of
the paper, in its finite ensemble formulation. The input energies
are specified directly in spectral coordinates.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]


section
variable [FiniteDimensional ℂ G] (e : (G →ₗ[ℂ] G) → ℝ)

def trialsFor (R S : G →ₗ[ℂ] G) : Set ℝ :=
  {r | ∃ (κ : Type) (_ : Fintype κ) (X : κ → G →ₗ[ℂ] G),
    Joins X R S ∧ (∑ i, e (X i)) = r}

def costFor (R S : G →ₗ[ℂ] G) := sInf (trialsFor e R S)

def centredFor (R S : G →ₗ[ℂ] G) :=
  costFor e R S - (costFor e R R + costFor e S S) / 2

def MixedFor : Prop := ∀ R S, (trialsFor e R S).Nonempty → 0 ≤ centredFor e R S

def PureFor : Prop := ∀ x y : G, ‖x‖ = 1 → ‖y‖ = 1 →
  0 ≤ centredFor e (outer x x) (outer y y)

end

variable {A I : Type*} [Fintype A] [Fintype I] [FiniteDimensional ℂ G]
variable (b : A → OrthonormalBasis I ℂ G) (D : A → I → I → ℝ)

theorem spectral_sufficient (hs : ∀ a i j, D a i j = D a j i)
    (hz : ∀ a i, D a i i = 0) (s t : ℕ)
    (ht : max (min s (finrank ℂ G - 1)) (min (2*s) (finrank ℂ G / 2)) ≤ t)
    (hp : PureFor (spectralEnergy b D t)) : MixedFor (spectralEnergy b D s) := by
  rw [← energy_eq b D t hs hz] at hp
  rw [← energy_eq b D s hs hz]
  exact pure_cost_to_mixed (family b) (weights D) (fun p => cut_symm (b p.1) p.2) s t ht hp

def powers (c p : A → ℝ) (r : A → I → ℝ) (a : A) (i j : I) : ℝ :=
  c a * |r a i - r a j| ^ (p a)

/-- Each observable has its own eigenbasis, real spectrum, real coefficient
and positive real exponent. The coefficient may have either sign. -/
theorem power_sufficient (c p : A → ℝ) (r : A → I → ℝ) (hpos : ∀ a, 0 < p a)
    (s t : ℕ)
    (ht : max (min s (finrank ℂ G - 1)) (min (2*s) (finrank ℂ G / 2)) ≤ t)
    (hp : PureFor (spectralEnergy b (powers c p r) t)) :
    MixedFor (spectralEnergy b (powers c p r) s) := by
  apply spectral_sufficient b _ _ _ s t ht hp
  · intro a i j
    unfold powers
    rw [abs_sub_comm]
  · intro a i
    simp [powers,Real.zero_rpow (hpos a).ne']

end PolarTest
