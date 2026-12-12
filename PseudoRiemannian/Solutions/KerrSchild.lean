import PseudoRiemannian.Solutions.KerrTetrad
import PseudoRiemannian.Matter.EnergyConditions.Basic

/-!
# The ingoing Kerr–Schild metric in spheroidal coordinates

With coordinates `(t, r, θ, ψ)`, where `t = v − r` for advanced time `v`,
the line element is

`−dt² + dr² − 2a sin²θ dr dψ + Σ dθ² + (r²+a²) sin²θ dψ²
 + (2Mr/Σ) (dt + dr − a sin²θ dψ)²`.

There is no `Δ` in a denominator. The axis and `Σ = 0` are excluded but both
horizon radii of rotating subextremal Kerr belong to this chart off the axis.
All assertions concern the chart, without assuming any global causal structure.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-- Domain of the ingoing spheroidal chart, independent of the mass. -/
def kerrSchildDomain (a : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < kerrSigma a (x 1) (x 2) ∧ Real.sin (x 2) ≠ 0}

theorem isOpen_kerrSchildDomain (a : ℝ) : IsOpen (kerrSchildDomain a) := by
  have hr : Continuous (fun x : Fin 4 → ℝ => x 1) := continuous_apply 1
  have hθ : Continuous (fun x : Fin 4 → ℝ => x 2) := continuous_apply 2
  have hS : Continuous (fun x : Fin 4 → ℝ => kerrSigma a (x 1) (x 2)) :=
    (hr.pow 2).add (continuous_const.mul (((Real.contDiff_cos (n := 0)).continuous.comp hθ).pow 2))
  exact (isOpen_lt (continuous_const (y := (0 : ℝ))) hS).inter
    (isOpen_ne_fun ((Real.contDiff_sin (n := 0)).continuous.comp hθ) (continuous_const (y := (0 : ℝ))))

/-- The ingoing Kerr–Schild coordinate matrix. -/
noncomputable def kerrSchildMatrix (M a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let s := Real.sin (x 2) ^ 2
  let S := kerrSigma a r (x 2)
  let H := 2 * M * r / S
  !![H - 1, H, 0, -a * s * H;
     H, 1 + H, 0, -a * s * (1 + H);
     0, 0, S, 0;
     -a * s * H, -a * s * (1 + H), 0, (r ^ 2 + a ^ 2) * s + a ^ 2 * s ^ 2 * H]

private theorem kerrSchild_det_aux (H S a s R : ℝ) :
    (!![H - 1, H, 0, -a * s * H;
        H, 1 + H, 0, -a * s * (1 + H);
        0, 0, S, 0;
        -a * s * H, -a * s * (1 + H), 0, R * s + a ^ 2 * s ^ 2 * H]).det =
      -(S * s * (R - a ^ 2 * s)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  ring

private theorem kerrSchild_sigma (a r θ : ℝ) :
    r ^ 2 + a ^ 2 - a ^ 2 * Real.sin θ ^ 2 = kerrSigma a r θ := by
  unfold kerrSigma
  rw [Real.sin_sq]
  ring

/-- The determinant is independent of the mass and can be nonzero at `Δ = 0`. -/
theorem kerrSchildMatrix_det (M a : ℝ) (x : Fin 4 → ℝ) :
    (kerrSchildMatrix M a x).det = -(kerrSigma a (x 1) (x 2) ^ 2 * Real.sin (x 2) ^ 2) := by
  unfold kerrSchildMatrix
  dsimp only
  rw [kerrSchild_det_aux, kerrSchild_sigma]
  ring

/-- Kerr as a regular metric through the roots of `Δ`, wherever `Σ > 0` and `sin θ ≠ 0`. -/
noncomputable def kerrSchildMetric (M a : ℝ) : MetricField 4 where
  domain := kerrSchildDomain a
  isOpen_domain := isOpen_kerrSchildDomain a
  val := kerrSchildMatrix M a
  symm := by
    intro x _
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  det_ne_zero := by
    intro x hx
    rw [kerrSchildMatrix_det]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hx.1.ne') (pow_ne_zero 2 hx.2))

private theorem ks_coord {k : WithTop ℕ∞} (i : Fin 4) :
    ContDiff ℝ k (fun y : Fin 4 → ℝ => y i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff

/-- Joint real analyticity in the mass and all chart coordinates. In particular,
continuation in the mass does not depend on a choice of horizon root. -/
theorem kerrSchildMetric_analyticAt (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrSchildDomain a)
    (i j : Fin 4) :
    AnalyticAt ℝ (fun p : ℝ × (Fin 4 → ℝ) => (kerrSchildMetric p.1 a).val p.2 i j) (M, x) := by
  let E := ℝ × (Fin 4 → ℝ)
  have hr : ContDiffAt ℝ ω (fun p : E => p.2 1) (M, x) :=
    ((ks_coord 1).comp contDiff_snd).contDiffAt
  have hs : ContDiffAt ℝ ω (fun p : E => Real.sin (p.2 2) ^ 2) (M, x) :=
    (((Real.contDiff_sin.comp (ks_coord 2)).pow 2).comp contDiff_snd).contDiffAt
  have hc : ContDiffAt ℝ ω (fun p : E => Real.cos (p.2 2) ^ 2) (M, x) :=
    (((Real.contDiff_cos.comp (ks_coord 2)).pow 2).comp contDiff_snd).contDiffAt
  have hS : ContDiffAt ℝ ω (fun p : E => kerrSigma a (p.2 1) (p.2 2)) (M, x) :=
    (hr.pow 2).add (contDiffAt_const.mul hc)
  have hH : ContDiffAt ℝ ω
      (fun p : E => 2 * p.1 * p.2 1 / kerrSigma a (p.2 1) (p.2 2)) (M, x) :=
    ((contDiffAt_const.mul contDiff_fst.contDiffAt).mul hr).div hS hx.1.ne'
  apply ContDiffAt.analyticAt
  fin_cases i <;> fin_cases j
  all_goals first
    | exact contDiffAt_const
    | exact hH.sub contDiffAt_const
    | exact hH
    | exact contDiffAt_const.add hH
    | exact hS
    | exact (contDiffAt_const.mul hs).mul hH
    | exact (contDiffAt_const.mul hs).mul (contDiffAt_const.add hH)
    | exact (((hr.pow 2).add contDiffAt_const).mul hs).add
        ((contDiffAt_const.mul (hs.pow 2)).mul hH)

/-- All coordinate entries are smooth on the full ingoing domain, including the horizons. -/
theorem kerrSchildMetric_isSmooth (M a : ℝ) (k : WithTop ℕ∞) :
    (kerrSchildMetric M a).IsSmooth k := by
  intro i j x hx
  have h : ContDiffAt ℝ k (fun y : Fin 4 → ℝ => (kerrSchildMetric M a).val y i j) x :=
    (kerrSchildMetric_analyticAt M a hx i j).contDiffAt.comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  exact h.contDiffWithinAt

end PseudoRiemannian
