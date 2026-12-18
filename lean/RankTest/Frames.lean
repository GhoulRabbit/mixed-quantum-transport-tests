import RankTest.Polar
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Common changes of column basis. Replacing the array by maps on the
column space makes the Gram identity and Parseval argument independent
of the original coordinates.
-/

open scoped InnerProductSpace ComplexConjugate
open Finset
noncomputable section
namespace PolarTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : Type*} [Fintype A] (B : A → E →ₗ[ℂ] E) (ε : A → ℝ)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

def GramMaps (V W : F →ₗ[ℂ] E) : Prop :=
  ∀ x y, ⟪V x, V y⟫_ℂ = ⟪W x, W y⟫_ℂ

theorem gram_from_basis {V W : F →ₗ[ℂ] E} (b : OrthonormalBasis ι ℂ F)
    (h : commonGram (V ∘ b) (W ∘ b)) : GramMaps V W := by
  intro x y
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  simp only [commonGram, Function.comp_apply] at h
  simp_rw [h]

theorem columns_as_maps (b : OrthonormalBasis ι ℂ F) {v w : ι → E}
    (hg : commonGram v w) :
    ∃ V W : F →ₗ[ℂ] E, V ∘ b = v ∧ W ∘ b = w ∧ GramMaps V W := by
  let V := b.toBasis.constr ℂ v
  let W := b.toBasis.constr ℂ w
  have hv : V ∘ b = v := funext fun i => b.toBasis.constr_basis ℂ v i
  have hw : W ∘ b = w := funext fun i => b.toBasis.constr_basis ℂ w i
  refine ⟨V,W,hv,hw,gram_from_basis b ?_⟩
  rw [hv, hw]
  exact hg

theorem parseval_two [FiniteDimensional ℂ F] (T : F →ₗ[ℂ] F)
    (b : OrthonormalBasis ι ℂ F) (c : OrthonormalBasis κ ℂ F) :
    (∑ i, ∑ j, ‖⟪b i, T (b j)⟫_ℂ‖^2) =
      ∑ i, ∑ j, ‖⟪c i, T (c j)⟫_ℂ‖^2 := by
  have ht (x : F) : (∑ j, ‖⟪x,T (b j)⟫_ℂ‖^2) = ‖LinearMap.adjoint T x‖^2 := by
    simp_rw [← LinearMap.adjoint_inner_left, norm_inner_symm (LinearMap.adjoint T x)]
    exact b.sum_sq_norm_inner _
  have hu (x : F) : (∑ j, ‖⟪x,T (c j)⟫_ℂ‖^2) = ‖LinearMap.adjoint T x‖^2 := by
    simp_rw [← LinearMap.adjoint_inner_left, norm_inner_symm (LinearMap.adjoint T x)]
    exact c.sum_sq_norm_inner _
  calc
    _ = ∑ i, ∑ j, ‖⟪c i,T (b j)⟫_ℂ‖^2 := by
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset κ))]
      simp_rw [b.sum_sq_norm_inner, c.sum_sq_norm_inner]
    _ = _ := by simp_rw [ht, hu]

theorem expand_gap (v w : ι → E) :
    gap B ε univ v w =
      ∑ a, ε a * ∑ i, ∑ j, ‖⟪v i,B a (v j)⟫_ℂ - ⟪w i,B a (w j)⟫_ℂ‖^2 := by
  unfold gap entry
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem gap_basis [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
    (V W : F →ₗ[ℂ] E) (b : OrthonormalBasis ι ℂ F) (c : OrthonormalBasis κ ℂ F) :
    gap B ε univ (V ∘ b) (W ∘ b) = gap B ε univ (V ∘ c) (W ∘ c) := by
  rw [expand_gap, expand_gap]
  refine Finset.sum_congr rfl fun a _ => congrArg (ε a * ·) ?_
  let T := LinearMap.adjoint V ∘ₗ B a ∘ₗ V - LinearMap.adjoint W ∘ₗ B a ∘ₗ W
  simpa only [T, LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_right,
    LinearMap.adjoint_inner_right, Function.comp_apply] using parseval_two T b c

theorem choose_column [FiniteDimensional ℂ F] (i : ι)
    (hd : Module.finrank ℂ F = Fintype.card ι) {x : F} (hx : x ≠ 0) :
    ∃ c : OrthonormalBasis ι ℂ F, c i = (‖x‖ : ℂ)⁻¹ • x := by
  classical
  let z := (‖x‖ : ℂ)⁻¹ • x
  let s : Set ι := {i}
  let v : ι → F := fun _ => z
  have hv : Orthonormal ℂ (s.restrict v) := by
    constructor
    · intro j
      exact norm_smul_inv_norm hx
    · intro j k hjk
      exact (hjk (Subtype.ext ((Set.mem_singleton_iff.mp j.property).trans
        (Set.mem_singleton_iff.mp k.property).symm))).elim
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hd
  exact ⟨b,hb i rfl⟩

end PolarTest
