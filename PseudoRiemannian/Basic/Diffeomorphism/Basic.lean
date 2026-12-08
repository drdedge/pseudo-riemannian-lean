import PseudoRiemannian.Basic.CurvatureDefs

/-!
# Pullback Metrics and Christoffel Symbol Transformation

This file defines the Jacobian matrix `jacobian Φ x`, proves the multivariable chain rule
(`partialDeriv_comp`) and symmetry of second derivatives (`partialDeriv_jacobian_comm`),
defines the pullback metric `MetricField.pullback`, and proves `pullback_val`, `pullback_inv`,
`pullback_isSmooth`, and the Christoffel symbol transformation law `pullback_christoffel`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

section Jacobian

variable {n : ℕ}

/-- The Jacobian matrix of `Φ : (Fin n → ℝ) → (Fin n → ℝ)` at `x`:
row `α`, column `μ` is `J^α_μ(x) = ∂_μ Φ^α(x)`. -/
noncomputable def jacobian (Φ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun α μ => partialDeriv μ (fun y => Φ y α) x

/-- Coordinate partial derivative of a component `Φ^α` via the Fréchet derivative of `Φ`. -/
private theorem jacobian_eq_fderiv_apply {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (α μ : Fin n) :
    jacobian Φ x α μ = fderiv ℝ Φ x (Pi.single μ 1) α := by
  unfold jacobian partialDeriv
  have hproj : HasFDerivAt (fun v : Fin n → ℝ => v α)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) α) (Φ x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) α).hasFDerivAt
  have hcomp := hproj.comp x hΦ.hasFDerivAt
  change (fderiv ℝ ((fun v : Fin n → ℝ => v α) ∘ Φ) x) (Pi.single μ 1) = _
  rw [hcomp.fderiv]
  rfl

/-- Multivariable chain rule for coordinate partial derivatives:
`∂_μ (f ∘ Φ)(x) = ∑ α, J^α_μ(x) * (∂_α f)(Φ x)`. -/
theorem partialDeriv_comp {f : (Fin n → ℝ) → ℝ} {Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (μ : Fin n) (hf : DifferentiableAt ℝ f (Φ x))
    (hΦ : DifferentiableAt ℝ Φ x) :
    partialDeriv μ (fun y => f (Φ y)) x =
      ∑ α : Fin n, jacobian Φ x α μ * partialDeriv α f (Φ x) := by
  have hcomp := hf.hasFDerivAt.comp x hΦ.hasFDerivAt
  unfold partialDeriv
  change (fderiv ℝ (f ∘ Φ) x) (Pi.single μ 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  set v : Fin n → ℝ := fderiv ℝ Φ x (Pi.single μ 1)
  have hv : v = ∑ α : Fin n, v α • Pi.single (M := fun _ : Fin n => ℝ) α (1 : ℝ) := by
    ext β
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, smul_eq_mul, jacobian_eq_fderiv_apply hΦ α μ]

/-- If `Φ` is `C^{k+1}` on an open set `U`, then each Jacobian entry `x ↦ J^α_μ(x)` is `C^k`
on `U`. -/
theorem contDiffOn_jacobian {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {U : Set (Fin n → ℝ)}
    {k : WithTop ℕ∞} (hU : IsOpen U) (hΦ : ContDiffOn ℝ (k + 1) Φ U) (α μ : Fin n) :
    ContDiffOn ℝ k (fun y => jacobian Φ y α μ) U :=
  contDiffOn_partialDeriv μ hU ((contDiffOn_pi.mp hΦ) α)

/-- Symmetry of second partial derivatives of `Φ`:
`∂_μ (J^α_ν)(x) = ∂_ν (J^α_μ)(x)` for `C^2` maps `Φ` on an open set `U`. -/
theorem partialDeriv_jacobian_comm {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U) (hΦ : ContDiffOn ℝ 2 Φ U) (α μ ν : Fin n) :
    partialDeriv μ (fun y => jacobian Φ y α ν) x =
      partialDeriv ν (fun y => jacobian Φ y α μ) x :=
  partialDeriv_comm μ ν hU hx ((contDiffOn_pi.mp hΦ) α)

/-- Componentwise identity `∑ α, (J x)⁻¹ μ α * J x α ν = δ_μ^ν` when `det (J x) ≠ 0`. -/
theorem sum_jacobian_inv_mul {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hdet : (jacobian Φ x).det ≠ 0) (μ ν : Fin n) :
    ∑ α : Fin n, (jacobian Φ x)⁻¹ μ α * jacobian Φ x α ν = if μ = ν then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul (jacobian Φ x)
    (isUnit_iff_ne_zero.mpr hdet)) μ) ν
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Componentwise identity `∑ μ, J x α μ * (J x)⁻¹ μ β = δ^α_β` when `det (J x) ≠ 0`. -/
theorem sum_jacobian_mul_inv {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hdet : (jacobian Φ x).det ≠ 0) (α β : Fin n) :
    ∑ μ : Fin n, jacobian Φ x α μ * (jacobian Φ x)⁻¹ μ β = if α = β then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv (jacobian Φ x)
    (isUnit_iff_ne_zero.mpr hdet)) α) β
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

end Jacobian

namespace MetricField

variable {n : ℕ}

/-- The pullback metric `(Φ^* g)_{μν}(x) = ∑ α β, J^α_μ(x) J^β_ν(x) g_{αβ}(Φ x)`
defined on an open set `U` where `Φ` maps into `g.domain` and has non-vanishing Jacobian
determinant. -/
noncomputable def pullback (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) : MetricField n where
  domain := U
  isOpen_domain := hU
  val x := (jacobian Φ x)ᵀ * g.val (Φ x) * jacobian Φ x
  symm x hx := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (g.symm (Φ x) (hmaps hx)).eq, Matrix.mul_assoc]
  det_ne_zero x hx := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero (hJ x hx) (g.det_ne_zero (Φ x) (hmaps hx))) (hJ x hx)

/-- Component formula for the pullback metric:
`(Φ^* g)_{μν}(x) = ∑ α, ∑ β, J^α_μ(x) J^β_ν(x) g_{αβ}(Φ x)`. -/
theorem pullback_val (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) (x : Fin n → ℝ) (μ ν : Fin n) :
    (g.pullback Φ U hU hmaps hJ).val x μ ν =
      ∑ α : Fin n, ∑ β : Fin n, jacobian Φ x α μ * jacobian Φ x β ν * g.val (Φ x) α β := by
  change (((jacobian Φ x)ᵀ * g.val (Φ x)) * jacobian Φ x) μ ν = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

/-- Matrix inverse formula for the pullback metric at `x ∈ U`:
`(Φ^* g)⁻¹(x) = J(x)⁻¹ g⁻¹(Φ x) (J(x)⁻¹)ᵀ`. -/
private theorem pullback_inv_matrix (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ U) :
    (g.pullback Φ U hU hmaps hJ).inv x =
      (jacobian Φ x)⁻¹ * g.inv (Φ x) * (jacobian Φ x)⁻¹ᵀ := by
  have hJu : IsUnit (jacobian Φ x).det := isUnit_iff_ne_zero.mpr (hJ x hx)
  have hJTu : IsUnit ((jacobian Φ x)ᵀ).det := by rw [Matrix.det_transpose]; exact hJu
  have hmul : ((jacobian Φ x)ᵀ * g.val (Φ x) * jacobian Φ x) *
      ((jacobian Φ x)⁻¹ * g.inv (Φ x) * (jacobian Φ x)⁻¹ᵀ) = 1 := by
    calc
      ((jacobian Φ x)ᵀ * g.val (Φ x) * jacobian Φ x) *
          ((jacobian Φ x)⁻¹ * g.inv (Φ x) * (jacobian Φ x)⁻¹ᵀ)
        = (jacobian Φ x)ᵀ * g.val (Φ x) * (jacobian Φ x * (jacobian Φ x)⁻¹) *
            g.inv (Φ x) * (jacobian Φ x)⁻¹ᵀ := by simp only [Matrix.mul_assoc]
      _ = (jacobian Φ x)ᵀ * (g.val (Φ x) * g.inv (Φ x)) * (jacobian Φ x)⁻¹ᵀ := by
            rw [Matrix.mul_nonsing_inv _ hJu, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (jacobian Φ x)ᵀ * ((jacobian Φ x)ᵀ)⁻¹ := by
            rw [g.mul_inv (hmaps hx), Matrix.mul_one, Matrix.transpose_nonsing_inv]
      _ = 1 := Matrix.mul_nonsing_inv _ hJTu
  exact Matrix.inv_eq_right_inv hmul

/-- Component formula for the inverse of the pullback metric at `x ∈ U`:
`(Φ^* g)^{μν}(x) = ∑ α, ∑ β, (J⁻¹)^μ_α(x) (J⁻¹)^ν_β(x) g^{αβ}(Φ x)`. -/
theorem pullback_inv (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ U) (μ ν : Fin n) :
    (g.pullback Φ U hU hmaps hJ).inv x μ ν =
      ∑ α : Fin n, ∑ β : Fin n,
        (jacobian Φ x)⁻¹ μ α * (jacobian Φ x)⁻¹ ν β * g.inv (Φ x) α β := by
  rw [g.pullback_inv_matrix Φ U hU hmaps hJ hx]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

/-- Smoothness of the pullback metric: if `g` is `C^k` and `Φ` is `C^{k+1}` on `U`,
then `g.pullback Φ U hU hmaps hJ` is `C^k` on `U`. -/
theorem pullback_isSmooth (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {k : WithTop ℕ∞}
    (hg : g.IsSmooth k) (hΦ : ContDiffOn ℝ (k + 1) Φ U) :
    (g.pullback Φ U hU hmaps hJ).IsSmooth k := by
  intro μ ν
  have heq : (fun x => (g.pullback Φ U hU hmaps hJ).val x μ ν) =
      fun x => ∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ x α μ * jacobian Φ x β ν * g.val (Φ x) α β := by
    ext x; exact g.pullback_val Φ U hU hmaps hJ x μ ν
  rw [heq]
  refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
  have hJa : ContDiffOn ℝ k (fun x => jacobian Φ x α μ) U := contDiffOn_jacobian hU hΦ α μ
  have hJb : ContDiffOn ℝ k (fun x => jacobian Φ x β ν) U := contDiffOn_jacobian hU hΦ β ν
  have hgcomp : ContDiffOn ℝ k (fun x => g.val (Φ x) α β) U :=
    (hg α β).comp (hΦ.of_le le_self_add) hmaps
  exact (hJa.mul hJb).mul hgcomp

/-- Partial derivative of the pullback metric components at `x ∈ U`. -/
private theorem partialDeriv_pullback_val (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ U)
    (hg : g.IsSmooth 1) (hΦ : ContDiffOn ℝ 2 Φ U) (μ ν σ : Fin n) :
    partialDeriv μ (fun y => (g.pullback Φ U hU hmaps hJ).val y ν σ) x =
      (∑ α : Fin n, ∑ β : Fin n,
        partialDeriv μ (fun y => jacobian Φ y α ν) x * jacobian Φ x β σ * g.val (Φ x) α β) +
      (∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ x α ν * partialDeriv μ (fun y => jacobian Φ y β σ) x * g.val (Φ x) α β) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        jacobian Φ x γ μ * jacobian Φ x α ν * jacobian Φ x β σ *
          partialDeriv γ (fun z => g.val z α β) (Φ x)) := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hΦd : DifferentiableAt ℝ Φ x :=
    differentiableAt_of_contDiffOn hU hx (by norm_num) hΦ
  have hJd : ∀ a b : Fin n, DifferentiableAt ℝ (fun y => jacobian Φ y a b) x := fun a b =>
    differentiableAt_of_contDiffOn hU hx le_rfl (contDiffOn_jacobian hU (h11.symm ▸ hΦ) a b)
  have hgd : ∀ a b : Fin n, DifferentiableAt ℝ (fun y => g.val (Φ y) a b) x := fun a b =>
    (g.differentiableAt_val (hmaps hx) le_rfl hg a b).comp x hΦd
  have heq : (fun y => (g.pullback Φ U hU hmaps hJ).val y ν σ) =
      fun y => ∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ y α ν * jacobian Φ y β σ * g.val (Φ y) α β := by
    ext y; exact g.pullback_val Φ U hU hmaps hJ y ν σ
  rw [heq]
  rw [partialDeriv_sum Finset.univ μ (fun α _ =>
    DifferentiableAt.fun_sum fun β _ => ((hJd α ν).fun_mul (hJd β σ)).fun_mul (hgd α β))]
  have hterm : ∀ α : Fin n,
      partialDeriv μ (fun y => ∑ β : Fin n,
        jacobian Φ y α ν * jacobian Φ y β σ * g.val (Φ y) α β) x =
      (∑ β : Fin n, partialDeriv μ (fun y => jacobian Φ y α ν) x *
          jacobian Φ x β σ * g.val (Φ x) α β) +
      (∑ β : Fin n, jacobian Φ x α ν *
          partialDeriv μ (fun y => jacobian Φ y β σ) x * g.val (Φ x) α β) +
      (∑ β : Fin n, ∑ γ : Fin n, jacobian Φ x γ μ * jacobian Φ x α ν *
          jacobian Φ x β σ * partialDeriv γ (fun z => g.val z α β) (Φ x)) := by
    intro α
    rw [partialDeriv_sum Finset.univ μ (fun β _ =>
      ((hJd α ν).fun_mul (hJd β σ)).fun_mul (hgd α β))]
    have hinner : ∀ β : Fin n,
        partialDeriv μ (fun y => jacobian Φ y α ν * jacobian Φ y β σ * g.val (Φ y) α β) x =
        partialDeriv μ (fun y => jacobian Φ y α ν) x * jacobian Φ x β σ * g.val (Φ x) α β +
        jacobian Φ x α ν * partialDeriv μ (fun y => jacobian Φ y β σ) x * g.val (Φ x) α β +
        ∑ γ : Fin n, jacobian Φ x γ μ * jacobian Φ x α ν * jacobian Φ x β σ *
          partialDeriv γ (fun z => g.val z α β) (Φ x) := by
      intro β
      rw [partialDeriv_mul μ ((hJd α ν).fun_mul (hJd β σ)) (hgd α β),
          partialDeriv_mul μ (hJd α ν) (hJd β σ),
          partialDeriv_comp μ (g.differentiableAt_val (hmaps hx) le_rfl hg α β) hΦd,
          Finset.mul_sum]
      have hsum :
          ∑ γ : Fin n, jacobian Φ x α ν * jacobian Φ x β σ *
              (jacobian Φ x γ μ * partialDeriv γ (fun z => g.val z α β) (Φ x)) =
          ∑ γ : Fin n, jacobian Φ x γ μ * jacobian Φ x α ν * jacobian Φ x β σ *
              partialDeriv γ (fun z => g.val z α β) (Φ x) :=
        Finset.sum_congr rfl fun γ _ => by ring
      rw [hsum]
      ring
    simp_rw [hinner, Finset.sum_add_distrib]
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Transformation law for Christoffel symbols of the first kind under pullback. -/
private theorem pullback_christoffelLower (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ U)
    (hg : g.IsSmooth 1) (hΦ : ContDiffOn ℝ 2 Φ U) (σ μ ν : Fin n) :
    (g.pullback Φ U hU hmaps hJ).christoffelLower σ μ ν x =
      ∑ γ : Fin n, jacobian Φ x γ σ *
        ((∑ α : Fin n, ∑ β : Fin n,
            jacobian Φ x α μ * jacobian Φ x β ν * g.christoffelLower γ α β (Φ x)) +
         (∑ α : Fin n,
            partialDeriv μ (fun y => jacobian Φ y α ν) x * g.val (Φ x) α γ)) := by
  unfold christoffelLower
  rw [g.partialDeriv_pullback_val Φ U hU hmaps hJ hx hg hΦ μ ν σ,
      g.partialDeriv_pullback_val Φ U hU hmaps hJ hx hg hΦ ν μ σ,
      g.partialDeriv_pullback_val Φ U hU hmaps hJ hx hg hΦ σ μ ν]
  -- Cancel the second-derivative terms using symmetry of ∂J and g
  have hJ1 :
      ∑ α : Fin n, ∑ β : Fin n,
        partialDeriv ν (fun y => jacobian Φ y α μ) x * jacobian Φ x β σ * g.val (Φ x) α β =
      ∑ α : Fin n, ∑ β : Fin n,
        partialDeriv μ (fun y => jacobian Φ y α ν) x * jacobian Φ x β σ * g.val (Φ x) α β := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [partialDeriv_jacobian_comm hU hx hΦ α ν μ]
  have hJ2 :
      ∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ x α ν * partialDeriv μ (fun y => jacobian Φ y β σ) x * g.val (Φ x) α β =
      ∑ α : Fin n, ∑ β : Fin n,
        partialDeriv σ (fun y => jacobian Φ y α μ) x * jacobian Φ x β ν * g.val (Φ x) α β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [partialDeriv_jacobian_comm hU hx hΦ α μ σ, g.symm_apply (hmaps hx) β α]
    ring
  have hJ3 :
      ∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ x α μ * partialDeriv ν (fun y => jacobian Φ y β σ) x * g.val (Φ x) α β =
      ∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ x α μ * partialDeriv σ (fun y => jacobian Φ y β ν) x * g.val (Φ x) α β := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [partialDeriv_jacobian_comm hU hx hΦ β ν σ]
  -- Align the ∂g triple sums to have outer sum over γ (paired with J^γ_σ), then α, β
  have hG1 :
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        jacobian Φ x γ μ * jacobian Φ x α ν * jacobian Φ x β σ *
          partialDeriv γ (fun z => g.val z α β) (Φ x) =
      ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ x γ σ * jacobian Φ x α μ * jacobian Φ x β ν *
          partialDeriv α (fun z => g.val z β γ) (Φ x) := by
    calc
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          jacobian Φ x γ μ * jacobian Φ x α ν * jacobian Φ x β σ *
            partialDeriv γ (fun z => g.val z α β) (Φ x)
        = ∑ β : Fin n, ∑ α : Fin n, ∑ γ : Fin n,
            jacobian Φ x γ μ * jacobian Φ x α ν * jacobian Φ x β σ *
              partialDeriv γ (fun z => g.val z α β) (Φ x) := Finset.sum_comm
      _ = ∑ β : Fin n, ∑ γ : Fin n, ∑ α : Fin n,
            jacobian Φ x γ μ * jacobian Φ x α ν * jacobian Φ x β σ *
              partialDeriv γ (fun z => g.val z α β) (Φ x) := by
            refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
      _ = ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
            jacobian Φ x γ σ * jacobian Φ x α μ * jacobian Φ x β ν *
              partialDeriv α (fun z => g.val z β γ) (Φ x) := by
            refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ =>
              Finset.sum_congr rfl fun β _ => by ring
  have hG2 :
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        jacobian Φ x γ ν * jacobian Φ x α μ * jacobian Φ x β σ *
          partialDeriv γ (fun z => g.val z α β) (Φ x) =
      ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ x γ σ * jacobian Φ x α μ * jacobian Φ x β ν *
          partialDeriv β (fun z => g.val z α γ) (Φ x) := by
    calc
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          jacobian Φ x γ ν * jacobian Φ x α μ * jacobian Φ x β σ *
            partialDeriv γ (fun z => g.val z α β) (Φ x)
        = ∑ β : Fin n, ∑ α : Fin n, ∑ γ : Fin n,
            jacobian Φ x γ ν * jacobian Φ x α μ * jacobian Φ x β σ *
              partialDeriv γ (fun z => g.val z α β) (Φ x) := Finset.sum_comm
      _ = ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
            jacobian Φ x γ σ * jacobian Φ x α μ * jacobian Φ x β ν *
              partialDeriv β (fun z => g.val z α γ) (Φ x) := by
            refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ =>
              Finset.sum_congr rfl fun β _ => by ring
  have hG3 :
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        jacobian Φ x γ σ * jacobian Φ x α μ * jacobian Φ x β ν *
          partialDeriv γ (fun z => g.val z α β) (Φ x) =
      ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ x γ σ * jacobian Φ x α μ * jacobian Φ x β ν *
          partialDeriv γ (fun z => g.val z α β) (Φ x) := by
    calc
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          jacobian Φ x γ σ * jacobian Φ x α μ * jacobian Φ x β ν *
            partialDeriv γ (fun z => g.val z α β) (Φ x)
        = ∑ α : Fin n, ∑ γ : Fin n, ∑ β : Fin n,
            jacobian Φ x γ σ * jacobian Φ x α μ * jacobian Φ x β ν *
              partialDeriv γ (fun z => g.val z α β) (Φ x) := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
            jacobian Φ x γ σ * jacobian Φ x α μ * jacobian Φ x β ν *
              partialDeriv γ (fun z => g.val z α β) (Φ x) := Finset.sum_comm
  rw [hJ1, hJ2, hJ3, hG1, hG2, hG3]
  -- Simplify RHS into the same form
  have hRHS :
      ∑ γ : Fin n, jacobian Φ x γ σ *
        ((∑ α : Fin n, ∑ β : Fin n, jacobian Φ x α μ * jacobian Φ x β ν *
            ((1 / 2 : ℝ) * (partialDeriv α (fun z => g.val z β γ) (Φ x) +
              partialDeriv β (fun z => g.val z α γ) (Φ x) -
              partialDeriv γ (fun z => g.val z α β) (Φ x)))) +
         (∑ α : Fin n,
            partialDeriv μ (fun y => jacobian Φ y α ν) x * g.val (Φ x) α γ)) =
      (1 / 2 : ℝ) * (
        (∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          jacobian Φ x γ σ * jacobian Φ x α μ * jacobian Φ x β ν *
            partialDeriv α (fun z => g.val z β γ) (Φ x)) +
        (∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          jacobian Φ x γ σ * jacobian Φ x α μ * jacobian Φ x β ν *
            partialDeriv β (fun z => g.val z α γ) (Φ x)) -
        (∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          jacobian Φ x γ σ * jacobian Φ x α μ * jacobian Φ x β ν *
            partialDeriv γ (fun z => g.val z α β) (Φ x))) +
      (∑ α : Fin n, ∑ β : Fin n,
        partialDeriv μ (fun y => jacobian Φ y α ν) x * jacobian Φ x β σ * g.val (Φ x) α β) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [mul_sub, mul_add]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => by ring
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hRHS]
  ring

/-- Christoffel symbol transformation law under a `C^2` local diffeomorphism `Φ` (`g` is `C^1`):
`Γ̃^l_{μν}(x) = ∑ ρ, (J⁻¹)^l_ρ(x) * (∑ α β, J^α_μ(x) J^β_ν(x) Γ^ρ_{αβ}(Φ x) + ∂_μ J^ρ_ν(x))`. -/
theorem pullback_christoffel (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ U)
    (hg : g.IsSmooth 1) (hΦ : ContDiffOn ℝ 2 Φ U) (l μ ν : Fin n) :
    (g.pullback Φ U hU hmaps hJ).christoffel l μ ν x =
      ∑ ρ : Fin n, (jacobian Φ x)⁻¹ l ρ *
        ((∑ α : Fin n, ∑ β : Fin n,
            jacobian Φ x α μ * jacobian Φ x β ν * g.christoffel ρ α β (Φ x)) +
         partialDeriv μ (fun y => jacobian Φ y ρ ν) x) := by
  unfold christoffel
  set A : Fin n → ℝ := fun γ =>
    (∑ α : Fin n, ∑ β : Fin n,
      jacobian Φ x α μ * jacobian Φ x β ν * g.christoffelLower γ α β (Φ x)) +
    (∑ α : Fin n,
      partialDeriv μ (fun y => jacobian Φ y α ν) x * g.val (Φ x) α γ)
  have hstep1 :
      ∑ σ : Fin n, (g.pullback Φ U hU hmaps hJ).inv x l σ *
        (g.pullback Φ U hU hmaps hJ).christoffelLower σ μ ν x =
      ∑ ρ : Fin n, (jacobian Φ x)⁻¹ l ρ *
        ∑ γ : Fin n, g.inv (Φ x) ρ γ * A γ := by
    calc
      ∑ σ : Fin n, (g.pullback Φ U hU hmaps hJ).inv x l σ *
          (g.pullback Φ U hU hmaps hJ).christoffelLower σ μ ν x
        = ∑ σ : Fin n, (∑ ρ : Fin n, ∑ τ : Fin n,
            (jacobian Φ x)⁻¹ l ρ * (jacobian Φ x)⁻¹ σ τ * g.inv (Φ x) ρ τ) *
            (∑ γ : Fin n, jacobian Φ x γ σ * A γ) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [g.pullback_inv Φ U hU hmaps hJ hx l σ,
              g.pullback_christoffelLower Φ U hU hmaps hJ hx hg hΦ σ μ ν]
      _ = ∑ σ : Fin n, ∑ ρ : Fin n, ∑ τ : Fin n, ∑ γ : Fin n,
            (jacobian Φ x)⁻¹ l ρ * g.inv (Φ x) ρ τ * A γ *
              (jacobian Φ x γ σ * (jacobian Φ x)⁻¹ σ τ) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ =>
            Finset.sum_congr rfl fun γ _ => by ring
      _ = ∑ ρ : Fin n, ∑ τ : Fin n, ∑ γ : Fin n, ∑ σ : Fin n,
            (jacobian Φ x)⁻¹ l ρ * g.inv (Φ x) ρ τ * A γ *
              (jacobian Φ x γ σ * (jacobian Φ x)⁻¹ σ τ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => Finset.sum_comm
      _ = ∑ ρ : Fin n, ∑ τ : Fin n, ∑ γ : Fin n,
            (jacobian Φ x)⁻¹ l ρ * g.inv (Φ x) ρ τ * A γ *
              (if γ = τ then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ =>
            Finset.sum_congr rfl fun γ _ => ?_
          rw [← Finset.mul_sum, sum_jacobian_mul_inv (hJ x hx) γ τ]
      _ = ∑ ρ : Fin n, (jacobian Φ x)⁻¹ l ρ *
            ∑ γ : Fin n, g.inv (Φ x) ρ γ * A γ := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          simp [mul_assoc]
  rw [hstep1]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  congr 1
  simp only [A, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    refine Finset.sum_congr rfl fun γ _ => by ring
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ α : Fin n, ∑ γ : Fin n,
          g.inv (Φ x) ρ γ * (partialDeriv μ (fun y => jacobian Φ y α ν) x * g.val (Φ x) α γ)
        = ∑ α : Fin n, partialDeriv μ (fun y => jacobian Φ y α ν) x *
            (∑ γ : Fin n, g.inv (Φ x) ρ γ * g.val (Φ x) γ α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [g.symm_apply (hmaps hx) α γ]
          ring
      _ = ∑ α : Fin n, partialDeriv μ (fun y => jacobian Φ y α ν) x *
            (if ρ = α then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [g.sum_inv_mul (hmaps hx) ρ α]
      _ = partialDeriv μ (fun y => jacobian Φ y ρ ν) x := by simp

end MetricField

end PseudoRiemannian
