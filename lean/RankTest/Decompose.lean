import RankTest.Cutoff

/-!
Recovering a decomposition from the two inertia bounds. We count
positive eigenvalues via their span and then pad the two lists of
rescaled eigenvectors with zeros, independently on the two sides.
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Finset Module
noncomputable section
namespace PolarTest

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {ι : Type*} [Fintype ι]

theorem diagonal_form (b : OrthonormalBasis ι ℂ G) (r : ι → ℝ)
    {X : G →ₗ[ℂ] G} (hd : ∀ i, X (b i) = (r i:ℂ) • b i) (x : G) :
    (⟪x, X x⟫_ℂ).re = ∑ i, r i * ‖⟪b i,x⟫_ℂ‖^2 := by
  have hx : X x = ∑ i, ⟪b i,x⟫_ℂ • ((r i:ℂ) • b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, hd, b.repr_apply_apply]
  rw [hx, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_smul_right, mul_left_comm,
    ← inner_conj_symm (𝕜 := ℂ) x (b i), Complex.mul_conj, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.sq_norm]

theorem positive_count (b : OrthonormalBasis ι ℂ G) (r : ι → ℝ)
    {X : G →ₗ[ℂ] G} (hd : ∀ i, X (b i) = (r i:ℂ) • b i)
    {k : ℕ} (h : ¬ Large k X) : Fintype.card {i // 0 < r i} ≤ k := by
  classical
  let u := fun i : {i // 0 < r i} => b i
  let U := Submodule.span ℂ (Set.range u)
  have hcard : finrank ℂ U = Fintype.card {i // 0 < r i} :=
    finrank_span_eq_card (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)
  by_contra! hk
  apply h
  refine ⟨U, by omega, ?_⟩
  intro x hx h1
  have out (i : ι) (hi : ¬ 0 < r i) : ⟪b i,x⟫_ℂ = 0 := by
    clear h1
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact b.orthonormal.inner_eq_zero (show i ≠ j.val from fun he => hi (he.symm ▸ j.property))
    | zero => exact inner_zero_right _
    | add y z _ _ hy hz => rw [inner_add_right,hy,hz,add_zero]
    | smul c y _ hy => rw [inner_smul_right,hy,mul_zero]
  have ex : ∃ i, ⟪b i,x⟫_ℂ ≠ 0 := by
    apply Classical.byContradiction
    intro hnone
    have hz (i : ι) : ⟪b i,x⟫_ℂ = 0 := not_ne_iff.mp (fun h => hnone ⟨i,h⟩)
    have h2 := b.sum_sq_norm_inner x
    simp [hz, h1] at h2
  rw [diagonal_form b r hd]
  apply Finset.sum_pos'
  · intro i _
    by_cases hi : 0 < r i
    · exact mul_nonneg hi.le (sq_nonneg _)
    · simp [out i hi]
  · obtain ⟨i,hi⟩ := ex
    have hp : 0 < r i := by_contra fun hn => hi (out i hn)
    exact ⟨i, mem_univ _, mul_pos hp (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi))⟩

theorem pad_columns {k : ℕ} (x : ι → G) (h : Fintype.card ι ≤ k) :
    ∃ y : Fin k → G, block y y = block x x := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin k) by simpa)
  let y := Function.extend e x (fun _ => (0:G))
  refine ⟨y, ?_⟩
  symm
  unfold block
  apply Fintype.sum_of_injective e e.injective
  · intro i hi
    have h0 : y i = 0 := Function.extend_apply' x _ i hi
    rw [h0]
    ext u
    rw [outer_apply, smul_zero, LinearMap.zero_apply]
  · intro i
    simp only [y, e.injective.extend_apply]

theorem sqrt_outer (t : ℝ) (x : G) (ht : 0 ≤ t) :
    outer ((Real.sqrt t:ℂ) • x) ((Real.sqrt t:ℂ) • x) = (t:ℂ) • outer x x := by
  ext u
  rw [LinearMap.smul_apply, outer_apply, outer_apply, inner_smul_left, Complex.conj_ofReal,
    smul_smul, mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt ht, mul_smul]

theorem realize_positive (b : OrthonormalBasis ι ℂ G) (r : ι → ℝ) {k : ℕ}
    (h : Fintype.card {i // 0 < r i} ≤ k) :
    ∃ y : Fin k → G, block y y = ∑ i, (↑(max (r i) 0):ℂ) • outer (b i) (b i) := by
  let x := fun i : {i // 0 < r i} => (Real.sqrt (r i):ℂ) • b i
  obtain ⟨y,hy⟩ := pad_columns x h
  refine ⟨y,hy.trans ?_⟩
  unfold block
  apply Fintype.sum_of_injective (fun i => i.val) Subtype.val_injective
  · intro i hi
    have hle : r i ≤ 0 := le_of_not_gt (fun hh => hi ⟨⟨i,hh⟩,rfl⟩)
    simp [max_eq_right hle]
  · intro i
    rw [max_eq_left i.property.le]
    exact sqrt_outer _ _ i.property.le

theorem spectral_split [FiniteDimensional ℂ G] {X : G →ₗ[ℂ] G}
    (hs : X.IsSymmetric) {k : ℕ} (hk : SmallBoth k X) :
    ∃ x y : Fin k → G, X = block x x - block y y := by
  let n := finrank ℂ G
  let b := hs.eigenvectorBasis (n := n) rfl
  let r := hs.eigenvalues (n := n) rfl
  have hd : ∀ i, X (b i) = (r i : ℂ) • b i := hs.apply_eigenvectorBasis rfl
  have hd' : ∀ i, (-X) (b i) = ((-r i:ℝ):ℂ) • b i := by
    intro i
    rw [LinearMap.neg_apply, hd, Complex.ofReal_neg, neg_smul]
  obtain ⟨x,hx⟩ := realize_positive b r (positive_count b r hd hk.1)
  obtain ⟨y,hy⟩ := realize_positive b (fun i => -r i)
    (positive_count b _ hd' hk.2)
  refine ⟨x,y,?_⟩
  rw [hx, hy, ← Finset.sum_sub_distrib]
  ext u
  conv_lhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, hd, b.repr_apply_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul, ← Complex.ofReal_sub]
  have he : max (r i) 0 - max (-r i) 0 = r i := by
    rcases le_total 0 (r i) with h|h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  rw [he, LinearMap.smul_apply, outer_apply, smul_comm]

end PolarTest
