import PseudoRiemannian.NP.Basic
import PseudoRiemannian.Solutions.KerrInvariants

/-!
# Newman–Penrose quantities of a metric at a point

Connects the pointwise NP layer (`PseudoRiemannian.NP.Basic`) to `MetricField 4`:

* `MetricField.weylT g x`: the Weyl tensor at `x` as a `Tensor4`.
* Petrov predicates of a metric at a point: `IsPetrovD`, `IsPetrovN`, `IsPetrovO`.
* `MetricField.weyl_eq_riemannLower_of_ricci_zero`: in a Ricci-flat point, Weyl = Riemann.
* `OrthonormalCoframe.frameTetrad`: the standard null tetrad `l = (E₀ + E₁)/√2`,
  `n = (E₀ - E₁)/√2`, `m = (E₂ + i E₃)/√2` of a Lorentzian orthonormal frame, a null tetrad of
  `g.val x`; its Weyl scalars are those of the frame components of the tensor
  (`frameTetrad_psi2`, …).
-/

namespace PseudoRiemannian

open NP

namespace MetricField

variable (g : MetricField 4)

/-- The Weyl tensor of `g` at `x` as a pointwise `(0, 4)` tensor. -/
noncomputable def weylT (x : Fin 4 → ℝ) : Tensor4 := fun a b c d => g.weyl a b c d x

/-- The covariant Riemann tensor of `g` at `x` as a pointwise `(0, 4)` tensor. -/
noncomputable def riemannT (x : Fin 4 → ℝ) : Tensor4 := fun a b c d => g.riemannLower a b c d x

/-- At a Ricci-flat point the Weyl tensor equals the covariant Riemann tensor. -/
theorem weyl_eq_riemannLower_of_ricci_zero {x : Fin 4 → ℝ} (h : ∀ μ ν, g.ricci μ ν x = 0)
    (α β μ ν : Fin 4) : g.weyl α β μ ν x = g.riemannLower α β μ ν x := by
  have hR : g.scalarCurvature x = 0 := by simp [scalarCurvature, h]
  simp [weyl, h, hR]

theorem weylT_eq_riemannT_of_ricci_zero {x : Fin 4 → ℝ} (h : ∀ μ ν, g.ricci μ ν x = 0) :
    g.weylT x = g.riemannT x := by
  funext α β μ ν
  exact g.weyl_eq_riemannLower_of_ricci_zero h α β μ ν

/-- Petrov type D at `x` (canonical form of the Weyl tensor in some null tetrad of `g.val x`). -/
def IsPetrovD (x : Fin 4 → ℝ) : Prop := IsTypeD (g.val x) (g.weylT x)

/-- Petrov type N at `x`. -/
def IsPetrovN (x : Fin 4 → ℝ) : Prop := IsTypeN (g.val x) (g.weylT x)

/-- Petrov type O at `x` (conformally flat at `x`). -/
def IsPetrovO (x : Fin 4 → ℝ) : Prop := IsTypeO (g.weylT x)

end MetricField

namespace OrthonormalCoframe

variable {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))

theorem pullForm_frame {x : Fin 4 → ℝ} (hx : x ∈ g.domain) :
    pullForm (e.frame x) (g.val x) = eta := by
  funext a b
  simp only [pullForm]
  rw [e.sum_val_mul_frame_mul_frame hx a b]
  simp [etaMatrix, Matrix.diagonal_apply]

/-- The standard null tetrad of an orthonormal frame, as a null tetrad of the metric. -/
noncomputable def frameTetrad {x : Fin 4 → ℝ} (hx : x ∈ g.domain) : NullTetrad (g.val x) :=
  stdTetrad.map (e.frame x) (e.pullForm_frame hx)

/-- Frame components of the covariant Riemann tensor are the pull-back along the frame. -/
theorem pull_frame_riemannT (x : Fin 4 → ℝ) :
    pull (e.frame x) (g.riemannT x) = e.frameRiemannLower x := rfl

variable {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (W : Tensor4)

theorem frameTetrad_psi0 : (e.frameTetrad hx).psi0 W = stdTetrad.psi0 (pull (e.frame x) W) :=
  NullTetrad.map_psi0 _ _ _ _
theorem frameTetrad_psi1 : (e.frameTetrad hx).psi1 W = stdTetrad.psi1 (pull (e.frame x) W) :=
  NullTetrad.map_psi1 _ _ _ _
theorem frameTetrad_psi2 : (e.frameTetrad hx).psi2 W = stdTetrad.psi2 (pull (e.frame x) W) :=
  NullTetrad.map_psi2 _ _ _ _
theorem frameTetrad_psi3 : (e.frameTetrad hx).psi3 W = stdTetrad.psi3 (pull (e.frame x) W) :=
  NullTetrad.map_psi3 _ _ _ _
theorem frameTetrad_psi4 : (e.frameTetrad hx).psi4 W = stdTetrad.psi4 (pull (e.frame x) W) :=
  NullTetrad.map_psi4 _ _ _ _

end OrthonormalCoframe

end PseudoRiemannian
