import RankTest.Cuts
import RankTest.Spectral

/-!
The auxiliary factor is repeated in each eigenbasis. The coefficients
depend only on the physical indices, including at repeated eigenvalues.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {A I : Type*} [Fintype A] [Fintype I]
variable (b : A → OrthonormalBasis I ℂ G) (D : A → I → I → ℝ)

def spectralEnergy (s : ℕ)
    (X : PiLp 2 (fun _ : Fin s => G) →ₗ[ℂ] PiLp 2 (fun _ : Fin s => G)) :=
  ∑ a, ∑ j : Σ _ : Fin s, I, ∑ i : Σ _ : Fin s, I,
    D a i.2 j.2 * ‖⟪lifted s (b a) i, X (lifted s (b a) j)⟫_ℂ‖^2

def family (p : A × I × I × Fin 3) := cutOperator (b p.1) p.2

def weights (p : A × I × I × Fin 3) := cutWeight (D p.1) p.2

theorem energy_eq [FiniteDimensional ℂ G] (s : ℕ)
    (hs : ∀ a i j, D a i j = D a j i) (hz : ∀ a i, D a i i = 0) :
    energy (fun p => copyOp (Fin s) (family b p)) (weights D) = spectralEnergy b D s := by
  classical
  funext X
  unfold energy spectralEnergy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [family,weights]
  have step (p : I × I × Fin 3) := copied_cost s (b a) (cutValue p)
    (cut_symm (b a) p) (cut_eigen (b a) p) X
  simp_rw [step,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul,cut_identity (D a) (hs a) (hz a)]

end PolarTest
