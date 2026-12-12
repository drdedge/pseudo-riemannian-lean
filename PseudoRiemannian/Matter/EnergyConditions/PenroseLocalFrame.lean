import PseudoRiemannian.Matter.EnergyConditions.CausalStructure

/-! # A pointwise coframe with prescribed observer -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open scoped Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ

variable {g : MetricField 4} {x : V}

/-- The reflection fixing the line of the sum interchanges two future unit vectors. -/
private theorem reflect_unit (hx : x ∈ g.domain) {a u : V}
    (ha : g.inner x a a = -1) (hu : g.inner x u u = -1) (h : g.inner x a u < 0) :
    ∃ R : V → V, (∀ v z, g.inner x (R v) (R z) = g.inner x v z) ∧ R u = a := by
  let b := fun i => a i + u i
  let d := g.inner x a u - 1
  have hd : d ≠ 0 := ne_of_lt (sub_neg.mpr (lt_trans h zero_lt_one))
  have hb : g.inner x b b = 2 * d := by
    unfold b d
    rw [g.inner_add_left, g.inner_add_right, g.inner_add_right, ha, hu, g.inner_symm hx u a]
    ring
  have hub : g.inner x u b = d := by
    unfold b d
    rw [g.inner_add_right, hu, g.inner_symm hx u a]
    ring
  let R := fun (v : V) i => (-1 : ℝ) * v i + (g.inner x v b / d) * b i
  refine ⟨R, ?_, ?_⟩
  · intro v z
    unfold R
    simp only [g.inner_add_left, g.inner_add_right, g.inner_smul_left, g.inner_smul_right]
    rw [hb, g.inner_symm hx b z]
    field_simp
    ring
  · funext i
    simp only [R, hub, div_self hd, one_mul]
    unfold b
    ring

private theorem observer_reflection (e : OrthonormalCoframe 3 g (-1))
    {w : V} (hx : x ∈ g.domain) (hw : g.IsTimelike x w) (hf : e.IsFutureDirected x w) :
    ∃ R : V → V, (∀ v z, g.inner x (R v) (R z) = g.inner x v z) ∧
      ∀ v, (∑ μ, e.coframe x 0 μ * R v μ) = -(g.inner x v w) / Real.sqrt (-g.inner x w w) := by
  let a := fun μ => e.frame x μ 0
  have ha : g.inner x a a = -1 := by
    rw [show g.inner x a a = _ from e.inner_frame_zero hx a]
    exact congrArg Neg.neg (by simpa [a] using e.sum_coframe_mul_frame hx 0 0)
  let r := Real.sqrt (-g.inner x w w)
  have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hw)
  have hsq : r ^ 2 = -g.inner x w w := Real.sq_sqrt (neg_pos.mpr hw).le
  let u := fun i => r⁻¹ * w i
  have hu : g.inner x u u = -1 := by
    unfold u
    rw [g.inner_smul_left, g.inner_smul_right]
    field_simp
    linarith only [hsq]
  have h : g.inner x a u < 0 := by
    unfold u
    rw [g.inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hr) ((e.isFutureDirected_iff_inner_frame_zero_neg hx w).mp hf)
  obtain ⟨R,hR,hua⟩ := reflect_unit hx ha hu h
  refine ⟨R,hR,fun v => ?_⟩
  have he := hR v u
  rw [hua, g.inner_symm hx (R v) a, e.inner_frame_zero hx, show g.inner x v u =
    r⁻¹ * g.inner x v w from g.inner_smul_right x r⁻¹ v w] at he
  change _ = _ / r
  rw [div_eq_inv_mul, mul_neg, ← he, neg_neg]

private theorem coord_gram (J : Mat) (i j : Fin 4) :
    (Jᵀ * g.val x * J) i j = g.inner x (fun k => J k i) (fun k => J k j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, MetricField.inner, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem gram_det (hx : x ∈ g.domain) {J C : Mat} (hJ : J.det ≠ 0)
    (h : ∀ i j, (Jᵀ * g.val x * J) i j = ∑ a, sigDiag 3 (-1) a * C a i * C a j) :
    C.det ≠ 0 := by
  have he : Jᵀ * g.val x * J = Cᵀ * etaMatrix 3 (-1) * C := by
    ext i j
    rw [h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, etaMatrix, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_comm]
  have hn : (Jᵀ * g.val x * J).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJ (g.det_ne_zero _ hx)) hJ
  intro hz
  rw [he, Matrix.det_mul, hz, mul_zero] at hn
  exact hn rfl

/-- Pull back the coframe after aligning its temporal dual with the observer. -/
theorem exists_observer_coframe (e : OrthonormalCoframe 3 g (-1)) {w : V}
    (hx : x ∈ g.domain) (hw : g.IsTimelike x w) (hf : e.IsFutureDirected x w)
    (J : Mat) (hJ : J.det ≠ 0) :
    ∃ C : Mat, C.det ≠ 0 ∧
      (∀ i j, (Jᵀ * g.val x * J) i j = ∑ a, sigDiag 3 (-1) a * C a i * C a j) ∧
      (∀ i, C 0 i = -(g.inner x (J *ᵥ Pi.single i 1) w) / Real.sqrt (-g.inner x w w)) := by
  obtain ⟨R,hR,ht⟩ := observer_reflection e hx hw hf
  let v := fun (i : Fin 4) k => J k i
  let C : Mat := fun a i => ∑ μ, e.coframe x a μ * R (v i) μ
  have hm (i j : Fin 4) :
      (Jᵀ * g.val x * J) i j = ∑ a, sigDiag 3 (-1) a * C a i * C a j := by
    rw [coord_gram, ← hR (v i) (v j), e.inner_eq_frame hx]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [sigDiag, Fin.cases_zero, Fin.cases_succ, neg_one_mul, one_mul, C]
  refine ⟨C,gram_det hx hJ hm,hm,fun i => ?_⟩
  have he : J *ᵥ Pi.single i 1 = v i := by
    funext k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, v]
  rw [he]
  exact ht (v i)

end PseudoRiemannian.Penrose.SpacetimeAtlas
