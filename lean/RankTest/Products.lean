import RankTest.Amplify

/-!
Pairing and marginals in rank-one coordinates. The output marginal
of the joint vector X is X X*, the input marginal X* X (with the
conjugate-space identification of the paper).
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {ι : Type*} [Fintype ι]

theorem outer_product (x y z w : G) :
    outer x y * outer z w = ⟪x,w⟫_ℂ • outer z y := by
  rw [outer_mul, outer_apply]
  ext u
  rw [outer_apply, LinearMap.smul_apply, outer_apply, smul_comm]

theorem block_product {x y : ι → G} (hg : commonGram x y)
    (u v : ι → G) : block x u * block v x = block y u * block v y := by
  unfold block
  simp only [Finset.sum_mul, Finset.mul_sum, outer_product]
  simp only [commonGram] at hg
  simp_rw [hg]

variable [FiniteDimensional ℂ G]

def first (X : G →ₗ[ℂ] G) := X * LinearMap.adjoint X
def second (X : G →ₗ[ℂ] G) := LinearMap.adjoint X * X

theorem block_adjoint (x y : ι → G) :
    LinearMap.adjoint (block x y) = block y x := by
  ext u
  apply ext_inner_right ℂ
  intro v
  rw [LinearMap.adjoint_inner_left, block_flip]

theorem first_block (x y : ι → G) :
    first (block x y) = block x y * block y x := by
  rw [first,block_adjoint]

theorem second_block (x y : ι → G) :
    second (block x y) = first (block y x) := by
  rw [second,block_adjoint,first_block]

theorem first_self {v w : ι → G} (h : commonGram v w) :
    first (block w v) = first (block v v) := by
  rw [first_block, first_block, block_product h v v]

theorem second_self {v w : ι → G} (h : commonGram v w) :
    second (block w v) = first (block w w) := by
  rw [second_block, first_block, first_block, block_product h w w]

def interaction (T X : G →ₗ[ℂ] G) : ℝ :=
  (LinearMap.trace ℂ G ((T * LinearMap.adjoint X) * (T * X))).re

theorem pair_trace (T : G →ₗ[ℂ] G) (u v w z : G) :
    LinearMap.trace ℂ G ((T * outer u v) * (T * outer w z)) =
    ⟪u,T z⟫_ℂ * ⟪w,T v⟫_ℂ := by
  rw [outer_mul,outer_mul,outer_product, map_smul,outer_trace,smul_eq_mul]

theorem interaction_sum {T : G →ₗ[ℂ] G} (hs : T.IsSymmetric) (v w : ι → G) :
    interaction T (block w v) =
      ∑ i, ∑ j, (⟪v i,T (v j)⟫_ℂ * conj ⟪w i,T (w j)⟫_ℂ).re := by
  unfold interaction
  rw [block_adjoint]
  simp only [block, Finset.mul_sum, Finset.sum_mul, map_sum, Complex.re_sum, pair_trace]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [symm_complex hs (w i) (w j)]

theorem interaction_square {T : G →ₗ[ℂ] G} (hs : T.IsSymmetric) (v w : ι → G) :
    interaction T (block v v) + interaction T (block w w) -
      2 * interaction T (block w v) =
    ∑ i, ∑ j, ‖⟪v i,T (v j)⟫_ℂ - ⟪w i,T (w j)⟫_ℂ‖^2 := by
  simp only [interaction_sum hs, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_conj,Complex.mul_conj,Complex.ofReal_re,Complex.ofReal_re,
    Complex.sq_norm,Complex.normSq_sub]

end PolarTest
