import PseudoRiemannian.Matter.EnergyConditions.PenroseFermi
import PseudoRiemannian.Matter.EnergyConditions.PenroseVariation

/-!
# Vector-valued screen variations in null Fermi coordinates

The field W is already expressed in ambient chart coordinates. Any
smooth profile vanishing at the terminal point is allowed. The nonlinear
part of the moving initial edge p is interpolated back to zero while a
quadratic displacement in the dual direction prescribes the additional
longitudinal acceleration.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "P" => (Fin 2 → ℝ)

/-- Coordinate variation with time coordinate 0 and variation parameter 1. -/
noncomputable def vectorMap (x k n : V) (T : ℝ) (p W : ℝ → V)
    (b : ℝ → ℝ) (q : P) : V :=
  x + q 0 • k + q 1 • W (q 0) + (1 - q 0 / T) • (p (q 1) - x - q 1 • W 0) +
    ((q 1)^2 * b (q 0) / 2) • n

variable {x k n a : V} {T : ℝ} {p W : ℝ → V} {b : ℝ → ℝ}

theorem vectorMap_smooth (x k n : V) (T : ℝ) (hp : ContDiff ℝ 3 p)
    (hW : ContDiff ℝ 3 W) (hb : ContDiff ℝ 3 b) :
    ContDiff ℝ 3 (vectorMap x k n T p W b) := by
  unfold vectorMap
  fun_prop

theorem vectorMap_central (k n : V) (T : ℝ) (W : ℝ → V) (b : ℝ → ℝ)
    (hx : p 0 = x) (t : ℝ) :
    vectorMap x k n T p W b ![t,0] = x + t • k := by
  simp [vectorMap, hx]

theorem vectorMap_start (x k n : V) (T : ℝ) (p W : ℝ → V) (h0 : b 0 = 0)
    (u : ℝ) : vectorMap x k n T p W b ![0,u] = p u := by
  simp only [vectorMap, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul,
    add_zero, zero_div, sub_zero, one_smul, h0, mul_zero]
  abel

theorem vectorMap_end (x k n : V) (p : ℝ → V) (hT : 0 < T) (hW : W T = 0)
    (hb : b T = 0) (u : ℝ) :
    vectorMap x k n T p W b ![T,u] = x + T • k := by
  simp [vectorMap, div_self hT.ne', hW, hb]

private theorem timeDeriv {f : P → ℝ} {t d : ℝ} (hf : DifferentiableAt ℝ f ![t,0])
    (hd : HasDerivAt (fun v => f ![v,0]) d t) :
    partialDeriv 0 f ![t,0] = d := by
  exact (hf.hasFDerivAt.comp_hasDerivAt t (Variation.col t 0)).unique hd

private theorem varDeriv {f : P → ℝ} {u t d : ℝ} (hf : DifferentiableAt ℝ f ![t,u])
    (hd : HasDerivAt (fun v => f ![t,v]) d u) :
    partialDeriv 1 f ![t,u] = d := by
  exact (hf.hasFDerivAt.comp_hasDerivAt u (Variation.row t u)).unique hd

private theorem coordDiff (x k n : V) (T : ℝ) (hp : ContDiff ℝ 3 p)
    (hW : ContDiff ℝ 3 W) (hb : ContDiff ℝ 3 b) (μ : Fin 4) (y : P) :
    DifferentiableAt ℝ (fun q => vectorMap x k n T p W b q μ) y :=
  (contDiff_pi.mp (vectorMap_smooth x k n T hp hW hb) μ).differentiable (by norm_num) y

private theorem partialDiff (x k n : V) (T : ℝ) (hp : ContDiff ℝ 3 p)
    (hW : ContDiff ℝ 3 W) (hb : ContDiff ℝ 3 b) (μ : Fin 4) (i : Fin 2) (y : P) :
    DifferentiableAt ℝ (partialDeriv i (fun q => vectorMap x k n T p W b q μ)) y :=
  differentiableAt_partialDeriv i isOpen_univ (mem_univ _) (by norm_num)
    (contDiff_pi.mp (vectorMap_smooth x k n T hp hW hb) μ).contDiffOn

private theorem varSlope (x k n : V) (T : ℝ) (hp : ContDiff ℝ 3 p)
    (hW : ContDiff ℝ 3 W) (hb : ContDiff ℝ 3 b) (t u : ℝ) (μ : Fin 4) :
    partialDeriv 1 (fun q => vectorMap x k n T p W b q μ) ![t,u] =
      W t μ + (1-t/T) * (deriv p u μ - W 0 μ) + u * b t * n μ := by
  apply varDeriv (coordDiff x k n T hp hW hb μ _)
  have hd := hasDerivAt_pi.mp ((hp.differentiable (by norm_num) u).hasDerivAt) μ
  have hi := hasDerivAt_id' u
  have h1 := (hi.mul_const (W t μ)).const_add (x μ + t * k μ)
  have h2 := (((hd.sub_const (x μ)).sub (hi.mul_const (W 0 μ))).const_mul (1 - t/T))
  have h3 := (((hi.pow 2).mul_const (b t)).div_const 2).mul_const (n μ)
  convert (h1.add h2).add h3 using 1
  <;> first | rfl | ring

theorem vectorMap_0 (k n : V) (T : ℝ) (hp : ContDiff ℝ 3 p)
    (hW : ContDiff ℝ 3 W) (hb : ContDiff ℝ 3 b) (hx : p 0 = x) (t : ℝ) (μ : Fin 4) :
    partialDeriv 0 (fun q => vectorMap x k n T p W b q μ) ![t,0] = k μ := by
  apply timeDeriv (coordDiff x k n T hp hW hb μ _)
  simp only [vectorMap_central k n T W b hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simpa using ((hasDerivAt_id' t).mul_const (k μ)).const_add (x μ)

theorem vectorMap_1 (x k n : V) (T : ℝ) (hp : ContDiff ℝ 3 p)
    (hW : ContDiff ℝ 3 W) (hb : ContDiff ℝ 3 b)
    (he : HasDerivAt p (W 0) 0) (t : ℝ) (μ : Fin 4) :
    partialDeriv 1 (fun q => vectorMap x k n T p W b q μ) ![t,0] = W t μ := by
  simp [varSlope x k n T hp hW hb, he.deriv]

theorem vectorMap_00 (k n : V) (T : ℝ) (hp : ContDiff ℝ 3 p)
    (hW : ContDiff ℝ 3 W) (hb : ContDiff ℝ 3 b) (hx : p 0 = x) (t : ℝ) (μ : Fin 4) :
    partialDeriv 0 (partialDeriv 0 (fun q => vectorMap x k n T p W b q μ)) ![t,0] = 0 := by
  apply timeDeriv (partialDiff x k n T hp hW hb μ 0 _)
  simp only [vectorMap_0 k n T hp hW hb hx]
  exact hasDerivAt_const _ _

theorem vectorMap_01 (x k n : V) (T : ℝ) (hp : ContDiff ℝ 3 p)
    (hW : ContDiff ℝ 3 W) (hb : ContDiff ℝ 3 b)
    (he : HasDerivAt p (W 0) 0) (t : ℝ) (μ : Fin 4) :
    partialDeriv 0 (partialDeriv 1 (fun q => vectorMap x k n T p W b q μ)) ![t,0] =
      deriv W t μ := by
  apply timeDeriv (partialDiff x k n T hp hW hb μ 1 _)
  simp only [vectorMap_1 x k n T hp hW hb he]
  exact hasDerivAt_pi.mp (hW.differentiable (by norm_num) t).hasDerivAt μ

theorem vectorMap_11 (x k n : V) (T : ℝ) (hp : ContDiff ℝ 3 p)
    (hW : ContDiff ℝ 3 W) (hb : ContDiff ℝ 3 b)
    (ha : HasDerivAt (deriv p) a 0) (t : ℝ) (μ : Fin 4) :
    partialDeriv 1 (partialDeriv 1 (fun q => vectorMap x k n T p W b q μ)) ![t,0] =
      (1-t/T) * a μ + b t * n μ := by
  apply varDeriv (partialDiff x k n T hp hW hb μ 1 _)
  simp only [varSlope x k n T hp hW hb]
  have h1 := (((hasDerivAt_pi.mp ha μ).sub_const (W 0 μ)).const_mul (1-t/T)).const_add (W t μ)
  have h2 := ((hasDerivAt_id' (0 : ℝ)).mul_const (b t)).mul_const (n μ)
  rw [one_mul] at h2
  exact h1.add h2

end PseudoRiemannian.Penrose
