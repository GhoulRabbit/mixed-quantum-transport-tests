import RankTest.Pencil

/-!
Partial traces of rectangular arrays are finite sums of rank-one maps.
The support estimate below is a dimension argument on a positive
subspace. Its vectors are detected by the first list of inner products.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {S : Type*} [Fintype S]

/-- The operator taking u to z times the inner product of x with u. -/
def outer (x z : G) : G →ₗ[ℂ] G where
  toFun u := ⟪x,u⟫_ℂ • z
  map_add' u v := by rw [inner_add_right, add_smul]
  map_smul' c u := by rw [inner_smul_right, mul_smul]; rfl

theorem outer_apply (x z u : G) : outer x z u = ⟪x,u⟫_ℂ • z := rfl

theorem outer_flip (x z u v : G) :
    ⟪outer x z u,v⟫_ℂ = ⟪u,outer z x v⟫_ℂ := by
  rw [outer_apply, outer_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm, mul_comm]

theorem outer_mul (T : G →ₗ[ℂ] G) (x z : G) :
    T * outer x z = outer x (T z) := by
  ext u
  change T (⟪x,u⟫_ℂ • z) = ⟪x,u⟫_ℂ • T z
  rw [map_smul]

theorem outer_trace [FiniteDimensional ℂ G] (x z : G) :
    LinearMap.trace ℂ G (outer x z) = ⟪x,z⟫_ℂ := by
  let b := stdOrthonormalBasis ℂ G
  rw [trace_diagonal b]
  simp only [outer_apply, inner_smul_right]
  exact b.sum_inner_mul_inner x z

def block (x z : S → G) := ∑ i, outer (x i) (z i)

theorem block_flip (x z : S → G) (u v : G) :
    ⟪block x z u,v⟫_ℂ = ⟪u,block z x v⟫_ℂ := by
  simp only [block, LinearMap.sum_apply, sum_inner, inner_sum, outer_flip]

theorem block_trace [FiniteDimensional ℂ G] (x z : S → G) :
    LinearMap.trace ℂ G (block x z) = ∑ i, ⟪x i,z i⟫_ℂ := by
  simp only [block, map_sum, outer_trace]

theorem block_expect [FiniteDimensional ℂ G] (T : G →ₗ[ℂ] G) (x z : S → G) :
    LinearMap.trace ℂ G (T * block x z) = ∑ i, ⟪x i,T (z i)⟫_ℂ := by
  simp only [block, Finset.mul_sum, outer_mul, map_sum, outer_trace]

theorem diagonal_block (x : S → G) : (block x x).IsSymmetric :=
  fun u v => block_flip x x u v

theorem block_pos (x : S → G) (u : G) : 0 ≤ (⟪u,block x x u⟫_ℂ).re := by
  simp only [block, LinearMap.sum_apply, inner_sum, outer_apply, inner_smul_right,
    Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [← inner_conj_symm (𝕜 := ℂ) u (x i), Complex.mul_conj,
    Complex.ofReal_re]
  exact Complex.normSq_nonneg _

def analyze (x : S → G) : G →ₗ[ℂ] (S → ℂ) where
  toFun u i := ⟪x i,u⟫_ℂ
  map_add' u v := by ext i; simp [inner_add_right]
  map_smul' c u := by ext i; simp [inner_smul_right]

theorem no_large_block (x y : S → G) :
    ¬ Large (Fintype.card S) (block x x - block y y) := by
  rintro ⟨U,hu,hU⟩
  let L := (analyze x).comp U.subtype
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro z hz
    by_contra hz'
    have hz0 : (z : G) ≠ 0 := fun h => hz' (Subtype.ext h)
    let u := (‖(z:G)‖:ℂ)⁻¹ • (z:G)
    have hp := hU u (U.smul_mem _ z.property) (norm_smul_inv_norm hz0)
    have hx : block x x u = 0 := by
      unfold block
      rw [LinearMap.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      have hzi : ⟪x i, (z:G)⟫_ℂ = 0 := congrFun hz i
      simp only [outer_apply, u, inner_smul_right, hzi, mul_zero, zero_smul]
    rw [LinearMap.sub_apply, hx, zero_sub, inner_neg_right, Complex.neg_re] at hp
    linarith [block_pos y u]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi] at hle
  exact (not_lt_of_ge hle) hu

theorem paired_small (x y : S → G) :
    SmallBoth (Fintype.card S) (block x x - block y y) := by
  refine ⟨no_large_block x y, ?_⟩
  rw [neg_sub]
  exact no_large_block y x

end PolarTest
