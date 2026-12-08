import PhyslibAlpha.Relativity.General.CoordinateMetric.RicciScalar
import PseudoRiemannian.Basic.RicciEinstein

/-!
# Bridge between PhysLib `CoordinateMetric` and `PseudoRiemannian.MetricField`

This module constructs a `PseudoRiemannian.MetricField (d + 1)` from any
`GeneralRelativity.CoordinateMetric d` via the coordinate chart equivalence
`chartEquiv d : (Fin (d + 1) → ℝ) ≃L[ℝ] SpaceTime d` induced by
`idxEquiv d : Fin (d + 1) ≃ Fin 1 ⊕ Fin d`, and proves term-by-term equality of:

* metric components (`val`) and inverse metric components (`inv`),
* coordinate partial derivatives (`partialDeriv` vs `SpaceTime.deriv`),
* Christoffel symbols (`christoffel`),
* mixed `(1, 3)` Riemann curvature tensor (`riemann` vs `riemannComp` / `riemann`),
* covariant `(0, 4)` Riemann curvature tensor (`riemannLower` vs `covariantRiemannComp` /
  `covariantRiemann`),
* Ricci tensor (`ricci` vs `ricciComp` / `ricciTensor`),
* Ricci scalar curvature (`scalarCurvature` vs `ricciScalar`).

All curvature comparison theorems hold at any point `x : Fin (d + 1) → ℝ` with
`M.domain ∈ nhds (chartEquiv d x)`, with no extra differentiability assumptions beyond what
PhysLib's packaged tensor API requires.
-/

namespace BridgePhyslib

open GeneralRelativity PseudoRiemannian TensorSpecies Tensor realLorentzTensor

/-! ## Index and chart equivalences -/

/-- Canonical index equivalence `Fin (d + 1) ≃ Fin 1 ⊕ Fin d` mapping `0 ↦ Sum.inl 0`
and `i.succ ↦ Sum.inr i`. -/
def idxEquiv (d : ℕ) : Fin (d + 1) ≃ Fin 1 ⊕ Fin d where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl
  right_inv s := by
    rcases s with i | j
    · fin_cases i; rfl
    · rfl

@[simp]
theorem idxEquiv_zero (d : ℕ) : idxEquiv d 0 = Sum.inl 0 := rfl

@[simp]
theorem idxEquiv_succ (d : ℕ) (i : Fin d) : idxEquiv d i.succ = Sum.inr i := rfl

@[simp]
theorem idxEquiv_symm_inl (d : ℕ) (i : Fin 1) : (idxEquiv d).symm (Sum.inl i) = 0 := rfl

@[simp]
theorem idxEquiv_symm_inr (d : ℕ) (i : Fin d) : (idxEquiv d).symm (Sum.inr i) = i.succ := rfl

/-- Continuous linear chart equivalence `(Fin (d + 1) → ℝ) ≃L[ℝ] SpaceTime d` identifying
standard coordinates on `Fin (d + 1) → ℝ` with `SpaceTime d` via `idxEquiv d`. -/
noncomputable def chartEquiv (d : ℕ) : (Fin (d + 1) → ℝ) ≃L[ℝ] SpaceTime d :=
  ((LinearEquiv.funCongrLeft ℝ ℝ (idxEquiv d).symm).trans
    (Lorentz.Vector.valLinearEquiv d).symm).toContinuousLinearEquiv

@[simp]
theorem chartEquiv_apply_coord (d : ℕ) (x : Fin (d + 1) → ℝ) (μ : Fin 1 ⊕ Fin d) :
    chartEquiv d x μ = x ((idxEquiv d).symm μ) := rfl

@[simp]
theorem chartEquiv_symm_apply (d : ℕ) (y : SpaceTime d) (μ : Fin (d + 1)) :
    (chartEquiv d).symm y μ = y (idxEquiv d μ) := rfl

/-- `chartEquiv d` sends the `μ`-th standard basis vector `Pi.single μ 1` to PhysLib's
`Lorentz.Vector.basis (idxEquiv d μ)`. -/
@[simp]
theorem chartEquiv_single (d : ℕ) (μ : Fin (d + 1)) :
    chartEquiv d (Pi.single μ (1 : ℝ)) = Lorentz.Vector.basis (idxEquiv d μ) := by
  ext ν
  simp only [chartEquiv_apply_coord, Pi.single_apply, Lorentz.Vector.basis_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((idxEquiv d).symm_apply_eq.mp h1).symm h2
  · exact absurd ((idxEquiv d).symm_apply_eq.mpr h2.symm) h1
  · rfl

/-! ## Partial derivatives along `chartEquiv` -/

/-- Coordinate partial derivatives of `f ∘ chartEquiv d` on `Fin (d + 1) → ℝ` agree
unconditionally with PhysLib's `SpaceTime.deriv` at `chartEquiv d x`. -/
theorem partialDeriv_comp_chartEquiv {d : ℕ} (f : SpaceTime d → ℝ)
    (μ : Fin (d + 1)) (x : Fin (d + 1) → ℝ) :
    partialDeriv μ (f ∘ chartEquiv d) x =
      SpaceTime.deriv (idxEquiv d μ) f (chartEquiv d x) := by
  unfold partialDeriv
  rw [SpaceTime.deriv_eq]
  by_cases hf : DifferentiableAt ℝ f (chartEquiv d x)
  · have hcomp := hf.hasFDerivAt.comp x (chartEquiv d).hasFDerivAt
    rw [hcomp.fderiv]
    simp [chartEquiv_single]
  · have hnot : ¬ DifferentiableAt ℝ (f ∘ chartEquiv d) x := by
      intro hfc
      have hsymm : DifferentiableAt ℝ ((f ∘ chartEquiv d) ∘ (chartEquiv d).symm)
          (chartEquiv d x) := by
        refine (by simpa using hfc : DifferentiableAt ℝ (f ∘ chartEquiv d)
          ((chartEquiv d).symm (chartEquiv d x))).comp (chartEquiv d x) ?_
        exact (chartEquiv d).symm.differentiableAt
      have heq : (f ∘ chartEquiv d) ∘ (chartEquiv d).symm = f := by
        ext y; simp
      rw [heq] at hsymm
      exact hf hsymm
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hf]
    simp

/-! ## Construction of `MetricField` from `CoordinateMetric` -/

/-- Construct a `PseudoRiemannian.MetricField (d + 1)` from a PhysLib
`GeneralRelativity.CoordinateMetric d` on the open domain
`interior (chartEquiv d ⁻¹' M.domain)`. -/
noncomputable def toMetricField {d : ℕ} (M : CoordinateMetric d) : MetricField (d + 1) where
  domain := interior (chartEquiv d ⁻¹' M.domain)
  isOpen_domain := isOpen_interior
  val x := Matrix.of fun μ ν => M.gComp (chartEquiv d x) (idxEquiv d μ) (idxEquiv d ν)
  symm x _ := by
    ext μ ν
    exact M.gComp_symm (chartEquiv d x) (idxEquiv d ν) (idxEquiv d μ)
  det_ne_zero x hx := by
    have hmem : chartEquiv d x ∈ M.domain :=
      interior_subset (s := chartEquiv d ⁻¹' M.domain) hx
    let G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.of fun μ ν => M.gComp (chartEquiv d x) (idxEquiv d μ) (idxEquiv d ν)
    let Ginv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.of fun μ ν => M.ginvComp (chartEquiv d x) (idxEquiv d μ) (idxEquiv d ν)
    have hmul : Ginv * G = 1 := by
      ext μ ν
      simp only [G, Ginv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Fintype.sum_equiv (idxEquiv d) _
        (fun ρ => M.ginvComp (chartEquiv d x) (idxEquiv d μ) ρ *
          M.gComp (chartEquiv d x) ρ (idxEquiv d ν)) (fun _ => rfl)]
      rw [M.sum_ginv_mul_g hmem (idxEquiv d μ) (idxEquiv d ν)]
      simp
    exact (Matrix.isUnit_det_of_left_inverse hmul).ne_zero

/-- If `M.domain` is a neighborhood of `chartEquiv d x`, then `x` lies in
`(toMetricField M).domain`. -/
theorem mem_toMetricField_domain_of_mem_nhds {d : ℕ} (M : CoordinateMetric d)
    {x : Fin (d + 1) → ℝ} (hdom : M.domain ∈ nhds (chartEquiv d x)) :
    x ∈ (toMetricField M).domain :=
  mem_interior_iff_mem_nhds.mpr
    ((chartEquiv d).continuous.continuousAt.preimage_mem_nhds hdom)

/-- Entrywise `C^k` smoothness of `M.gComp` on `M.domain` transfers to `(toMetricField M).IsSmooth k`. -/
theorem toMetricField_isSmooth {d : ℕ} (M : CoordinateMetric d) {k : WithTop ℕ∞}
    (hM : ∀ a b, ContDiffOn ℝ k (fun y => M.gComp y a b) M.domain) :
    (toMetricField M).IsSmooth k := by
  intro μ ν
  have hcomp : ContDiffOn ℝ k ((fun y => M.gComp y (idxEquiv d μ) (idxEquiv d ν)) ∘ chartEquiv d)
      (interior (chartEquiv d ⁻¹' M.domain)) :=
    (hM (idxEquiv d μ) (idxEquiv d ν)).comp (chartEquiv d).contDiff.contDiffOn
      (fun _ hx => interior_subset (s := chartEquiv d ⁻¹' M.domain) hx)
  exact hcomp

/-! ## Term-by-term comparison theorems -/

/-- Metric components `(toMetricField M).val` agree with `M.gComp`. -/
@[simp]
theorem toMetricField_val {d : ℕ} (M : CoordinateMetric d) (x : Fin (d + 1) → ℝ)
    (μ ν : Fin (d + 1)) :
    (toMetricField M).val x μ ν = M.gComp (chartEquiv d x) (idxEquiv d μ) (idxEquiv d ν) :=
  rfl

/-- Inverse metric components `(toMetricField M).inv` agree with `M.ginvComp` wherever
`chartEquiv d x ∈ M.domain`. -/
theorem toMetricField_inv {d : ℕ} (M : CoordinateMetric d) {x : Fin (d + 1) → ℝ}
    (hx : chartEquiv d x ∈ M.domain) (μ ν : Fin (d + 1)) :
    (toMetricField M).inv x μ ν = M.ginvComp (chartEquiv d x) (idxEquiv d μ) (idxEquiv d ν) := by
  let Ginv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun a b => M.ginvComp (chartEquiv d x) (idxEquiv d a) (idxEquiv d b)
  have hmul : (toMetricField M).val x * Ginv = 1 := by
    ext a b
    simp only [toMetricField_val, Ginv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_equiv (idxEquiv d) _
      (fun ρ => M.gComp (chartEquiv d x) (idxEquiv d a) ρ *
        M.ginvComp (chartEquiv d x) ρ (idxEquiv d b)) (fun _ => rfl)]
    rw [M.sum_g_mul_ginv hx (idxEquiv d a) (idxEquiv d b)]
    simp
  have hinv : (toMetricField M).inv x = Ginv := Matrix.inv_eq_right_inv hmul
  exact congrFun (congrFun hinv μ) ν

/-- Christoffel symbols `(toMetricField M).christoffel` agree with `M.christoffel` wherever
`chartEquiv d x ∈ M.domain`. -/
theorem toMetricField_christoffel {d : ℕ} (M : CoordinateMetric d) {x : Fin (d + 1) → ℝ}
    (hx : chartEquiv d x ∈ M.domain) (ρ μ ν : Fin (d + 1)) :
    (toMetricField M).christoffel ρ μ ν x =
      M.christoffel (chartEquiv d x) (idxEquiv d ρ) (idxEquiv d μ) (idxEquiv d ν) := by
  unfold MetricField.christoffel MetricField.christoffelLower
  rw [M.christoffel_formula, Finset.mul_sum]
  rw [Fintype.sum_equiv (idxEquiv d) _
    (fun l => (1 / 2 : ℝ) * (M.ginvComp (chartEquiv d x) (idxEquiv d ρ) l *
      (SpaceTime.deriv (idxEquiv d μ) (fun y => M.gComp y (idxEquiv d ν) l) (chartEquiv d x) +
       SpaceTime.deriv (idxEquiv d ν) (fun y => M.gComp y (idxEquiv d μ) l) (chartEquiv d x) -
       SpaceTime.deriv l (fun y => M.gComp y (idxEquiv d μ) (idxEquiv d ν)) (chartEquiv d x))))]
  intro σ
  rw [toMetricField_inv M hx ρ σ]
  have h1 : partialDeriv μ (fun y => (toMetricField M).val y ν σ) x =
      SpaceTime.deriv (idxEquiv d μ) (fun y => M.gComp y (idxEquiv d ν) (idxEquiv d σ))
        (chartEquiv d x) :=
    partialDeriv_comp_chartEquiv (fun y => M.gComp y (idxEquiv d ν) (idxEquiv d σ)) μ x
  have h2 : partialDeriv ν (fun y => (toMetricField M).val y μ σ) x =
      SpaceTime.deriv (idxEquiv d ν) (fun y => M.gComp y (idxEquiv d μ) (idxEquiv d σ))
        (chartEquiv d x) :=
    partialDeriv_comp_chartEquiv (fun y => M.gComp y (idxEquiv d μ) (idxEquiv d σ)) ν x
  have h3 : partialDeriv σ (fun y => (toMetricField M).val y μ ν) x =
      SpaceTime.deriv (idxEquiv d σ) (fun y => M.gComp y (idxEquiv d μ) (idxEquiv d ν))
        (chartEquiv d x) :=
    partialDeriv_comp_chartEquiv (fun y => M.gComp y (idxEquiv d μ) (idxEquiv d ν)) σ x
  rw [h1, h2, h3]
  ring

/-- Mixed `(1, 3)` Riemann curvature components `(toMetricField M).riemann` agree with
`M.riemannComp` whenever `M.domain ∈ nhds (chartEquiv d x)`. -/
theorem toMetricField_riemann {d : ℕ} (M : CoordinateMetric d) {x : Fin (d + 1) → ℝ}
    (hdom : M.domain ∈ nhds (chartEquiv d x)) (ρ σ μ ν : Fin (d + 1)) :
    (toMetricField M).riemann ρ σ μ ν x =
      M.riemannComp (chartEquiv d x) (idxEquiv d ρ) (idxEquiv d σ) (idxEquiv d μ) (idxEquiv d ν) := by
  have hx : chartEquiv d x ∈ M.domain := mem_of_mem_nhds hdom
  have hpre : chartEquiv d ⁻¹' M.domain ∈ nhds x :=
    (chartEquiv d).continuous.continuousAt.preimage_mem_nhds hdom
  have hpd : ∀ (α a b c : Fin (d + 1)),
      partialDeriv α ((toMetricField M).christoffel a b c) x =
        SpaceTime.deriv (idxEquiv d α)
          (fun y => M.christoffel y (idxEquiv d a) (idxEquiv d b) (idxEquiv d c))
          (chartEquiv d x) := by
    intro α a b c
    have heq : (toMetricField M).christoffel a b c =ᶠ[nhds x]
        (fun y => M.christoffel y (idxEquiv d a) (idxEquiv d b) (idxEquiv d c)) ∘ chartEquiv d :=
      Filter.eventuallyEq_of_mem hpre fun y hy => toMetricField_christoffel M hy a b c
    rw [partialDeriv_congr_of_eventuallyEq α heq, partialDeriv_comp_chartEquiv]
  unfold MetricField.riemann
  rw [M.riemannComp_formula, hpd μ ρ ν σ, hpd ν ρ μ σ, Finset.sum_sub_distrib]
  have hs1 :
      ∑ lam : Fin (d + 1),
          (toMetricField M).christoffel ρ μ lam x * (toMetricField M).christoffel lam ν σ x =
        ∑ l : Fin 1 ⊕ Fin d,
          M.christoffel (chartEquiv d x) (idxEquiv d ρ) (idxEquiv d μ) l *
            M.christoffel (chartEquiv d x) l (idxEquiv d ν) (idxEquiv d σ) := by
    refine Fintype.sum_equiv (idxEquiv d) _ _ fun lam => ?_
    rw [toMetricField_christoffel M hx ρ μ lam, toMetricField_christoffel M hx lam ν σ]
  have hs2 :
      ∑ lam : Fin (d + 1),
          (toMetricField M).christoffel ρ ν lam x * (toMetricField M).christoffel lam μ σ x =
        ∑ l : Fin 1 ⊕ Fin d,
          M.christoffel (chartEquiv d x) (idxEquiv d ρ) (idxEquiv d ν) l *
            M.christoffel (chartEquiv d x) l (idxEquiv d μ) (idxEquiv d σ) := by
    refine Fintype.sum_equiv (idxEquiv d) _ _ fun lam => ?_
    rw [toMetricField_christoffel M hx ρ ν lam, toMetricField_christoffel M hx lam μ σ]
  rw [hs1, hs2]
  ring

/-- Mixed `(1, 3)` Riemann curvature components `(toMetricField M).riemann` agree with the
standard-basis components of PhysLib's tensor `M.riemann`. -/
theorem toMetricField_riemann_eq_basis_repr {d : ℕ} (M : CoordinateMetric d) {x : Fin (d + 1) → ℝ}
    (hdom : M.domain ∈ nhds (chartEquiv d x)) (ρ σ μ ν : Fin (d + 1)) :
    (toMetricField M).riemann ρ σ μ ν x =
      (Tensor.basis _).repr (M.riemann (chartEquiv d x))
        ![idxEquiv d ρ, idxEquiv d σ, idxEquiv d μ, idxEquiv d ν] := by
  simpa [M.riemann_basis_repr_apply] using toMetricField_riemann M hdom ρ σ μ ν

/-- Covariant `(0, 4)` Riemann curvature components `(toMetricField M).riemannLower` agree with
`M.covariantRiemannComp` whenever `M.domain ∈ nhds (chartEquiv d x)`. -/
theorem toMetricField_riemannLower {d : ℕ} (M : CoordinateMetric d) {x : Fin (d + 1) → ℝ}
    (hdom : M.domain ∈ nhds (chartEquiv d x)) (α σ μ ν : Fin (d + 1)) :
    (toMetricField M).riemannLower α σ μ ν x =
      M.covariantRiemannComp (chartEquiv d x)
        (idxEquiv d α) (idxEquiv d σ) (idxEquiv d μ) (idxEquiv d ν) := by
  unfold MetricField.riemannLower
  rw [M.covariantRiemannComp_formula]
  refine Fintype.sum_equiv (idxEquiv d) _ _ fun ρ => ?_
  rw [toMetricField_val, toMetricField_riemann M hdom ρ σ μ ν]

/-- Covariant `(0, 4)` Riemann curvature components `(toMetricField M).riemannLower` agree with
the standard-basis components of PhysLib's tensor `M.covariantRiemann`. -/
theorem toMetricField_riemannLower_eq_basis_repr {d : ℕ} (M : CoordinateMetric d)
    {x : Fin (d + 1) → ℝ} (hdom : M.domain ∈ nhds (chartEquiv d x)) (α σ μ ν : Fin (d + 1)) :
    (toMetricField M).riemannLower α σ μ ν x =
      (Tensor.basis _).repr (M.covariantRiemann (chartEquiv d x))
        ![idxEquiv d α, idxEquiv d σ, idxEquiv d μ, idxEquiv d ν] := by
  simpa [M.covariantRiemann_basis_repr_apply] using toMetricField_riemannLower M hdom α σ μ ν

/-- Ricci tensor components `(toMetricField M).ricci` agree with `M.ricciComp` whenever
`M.domain ∈ nhds (chartEquiv d x)`. -/
theorem toMetricField_ricci {d : ℕ} (M : CoordinateMetric d) {x : Fin (d + 1) → ℝ}
    (hdom : M.domain ∈ nhds (chartEquiv d x)) (σ ν : Fin (d + 1)) :
    (toMetricField M).ricci σ ν x =
      M.ricciComp (chartEquiv d x) (idxEquiv d σ) (idxEquiv d ν) := by
  unfold MetricField.ricci
  rw [M.ricciComp_def]
  refine Fintype.sum_equiv (idxEquiv d) _ _ fun ρ => ?_
  exact toMetricField_riemann M hdom ρ σ ρ ν

/-- Ricci tensor components `(toMetricField M).ricci` agree with PhysLib's packaged
`M.ricciTensor` for a `C²` metric. -/
theorem toMetricField_ricci_eq_ricciTensor_comp {d : ℕ} (M : CoordinateMetric d)
    {x : Fin (d + 1) → ℝ} (hdom : M.domain ∈ nhds (chartEquiv d x))
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => M.gComp y i j) (chartEquiv d x))
    (σ ν : Fin (d + 1)) :
    (toMetricField M).ricci σ ν x =
      (M.ricciTensor hdom hgC2).comp (idxEquiv d σ) (idxEquiv d ν) := by
  rw [M.ricciTensor_comp]
  exact toMetricField_ricci M hdom σ ν

/-- Ricci scalar curvature `(toMetricField M).scalarCurvature` agrees with `M.ricciScalar`
whenever `M.domain ∈ nhds (chartEquiv d x)`. -/
theorem toMetricField_scalarCurvature {d : ℕ} (M : CoordinateMetric d) {x : Fin (d + 1) → ℝ}
    (hdom : M.domain ∈ nhds (chartEquiv d x)) :
    (toMetricField M).scalarCurvature x = M.ricciScalar (chartEquiv d x) := by
  have hx : chartEquiv d x ∈ M.domain := mem_of_mem_nhds hdom
  unfold MetricField.scalarCurvature
  rw [M.ricciScalar_def]
  refine Fintype.sum_equiv (idxEquiv d) _ _ fun σ => ?_
  refine Fintype.sum_equiv (idxEquiv d) _ _ fun ν => ?_
  rw [toMetricField_inv M hx σ ν, toMetricField_ricci M hdom σ ν]

end BridgePhyslib
