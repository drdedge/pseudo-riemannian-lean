import PseudoRiemannian.Basic.PartialDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fin.VecNotation

/-! # An explicit coordinate variation for an adapted null ray -/

namespace PseudoRiemannian.Penrose

local notation "V" => (Fin 4 → ℝ)
local notation "Q" => (Fin 3 → ℝ)

/-- The second coordinate moves the starting point along a given curve.
The third coordinate is an independent linear correction. -/
noncomputable def fermiMap (x k n : V) (T : ℝ) (p : ℝ → V) (q : Q) : V :=
  x + q 0 • k + (1 - q 0 / T) • (p (T * q 1) - x) + q 2 • n

theorem fermiMap_smooth (x k n : V) (T : ℝ) {p : ℝ → V} (hp : ContDiff ℝ 3 p) :
    ContDiff ℝ 3 (fermiMap x k n T p) := by
  unfold fermiMap
  fun_prop

private theorem project_deriv {f : ℝ → ℝ} {d : ℝ} (j : Fin 3) (q : Q)
    (h : HasDerivAt f d (q j)) : DifferentiableAt ℝ (fun y : Q => f (y j)) q :=
  h.differentiableAt.comp q (differentiableAt_apply _ _)

private theorem block {b : ℝ → ℝ} {d : ℝ} (T : ℝ) (i : Fin 3) (q : Q)
    (hb : HasDerivAt b d (q 1)) :
    partialDeriv i (fun y : Q => (1 - y 0 / T) * b (y 1)) q =
      (if 0 = i then -(1 / T) else 0) * b (q 1) +
        (1 - q 0 / T) * (if 1 = i then d else 0) := by
  have ha : HasDerivAt (fun u : ℝ => 1 - u / T) (-(1 / T)) (q 0) :=
    ((hasDerivAt_id' (q 0)).div_const T).const_sub _
  rw [partialDeriv_mul i (project_deriv 0 q ha) (project_deriv 1 q hb),
    partialDeriv_comp_coord_of_hasDerivAt i 0 ha,
    partialDeriv_comp_coord_of_hasDerivAt i 1 hb]

private theorem slope {p : ℝ → V} (hp : Differentiable ℝ p)
    (μ : Fin 4) (T y : ℝ) :
    HasDerivAt (fun u => p (T * u) μ) (T * deriv p (T*y) μ) y := by
  have hd : HasDerivAt (fun u => T * u) T y := by
    simpa using (hasDerivAt_id' y).const_mul T
  exact hasDerivAt_pi.mp ((hp _).hasDerivAt.scomp y hd) μ

private theorem coordinate (x k n : V) (T : ℝ) {p : ℝ → V}
    (hp : ContDiff ℝ 3 p) (μ : Fin 4) (i : Fin 3) (q : Q) :
    partialDeriv i (fun y => fermiMap x k n T p y μ) q =
      (if 0 = i then k μ else 0) +
      ((if 0 = i then -(1 / T) else 0) * (p (T * q 1) μ - x μ) +
      (1 - q 0 / T) * (if 1 = i then T * deriv p (T * q 1) μ else 0)) +
      (if 2 = i then n μ else 0) := by
  have h0 : HasDerivAt (fun u : ℝ => x μ + u * k μ) (k μ) (q 0) := by
    simpa using ((hasDerivAt_id' (q 0)).mul_const (k μ)).const_add (x μ)
  have h1 := (slope (hp.differentiable (by norm_num)) μ T (q 1)).sub_const (x μ)
  have h2 : HasDerivAt (fun u : ℝ => u * n μ) (n μ) (q 2) := by
    simpa using (hasDerivAt_id' (q 2)).mul_const (n μ)
  have hb : DifferentiableAt ℝ
      (fun y : Q => (1 - y 0 / T) * (p (T * y 1) μ - x μ)) q :=
    DifferentiableAt.fun_mul (by fun_prop) (project_deriv 1 q h1)
  simp only [fermiMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  rw [partialDeriv_add i ((project_deriv 0 q h0).fun_add hb) (project_deriv 2 q h2),
    partialDeriv_add i (project_deriv 0 q h0) hb,
    partialDeriv_comp_coord_of_hasDerivAt i 0 h0, block T i q h1,
    partialDeriv_comp_coord_of_hasDerivAt i 2 h2]

theorem fermiMap_central (k n : V) {T : ℝ} {p : ℝ → V} {x : V}
    (hx : p 0 = x) (t : ℝ) : fermiMap x k n T p ![t,0,0] = x + t • k := by
  simp [fermiMap, hx]

theorem fermiMap_0 (k n : V) {T : ℝ} {p : ℝ → V} {x e a : V}
    (_hT : 0 < T) (hp : ContDiff ℝ 3 p) (hx : p 0 = x) (_he : HasDerivAt p e 0)
    (_ha : HasDerivAt (deriv p) a 0) (t : ℝ) (μ : Fin 4) :
    partialDeriv 0 (fun y => fermiMap x k n T p y μ) ![t,0,0] =
      k μ := by
  rw [coordinate x k n T hp]
  simp [hx]

theorem fermiMap_1 (k n : V) {T : ℝ} {p : ℝ → V} {x e a : V}
    (hT : 0 < T) (hp : ContDiff ℝ 3 p) (_hx : p 0 = x) (he : HasDerivAt p e 0)
    (_ha : HasDerivAt (deriv p) a 0) (t : ℝ) (μ : Fin 4) :
    partialDeriv 1 (fun y => fermiMap x k n T p y μ) ![t,0,0] =
      (T - t) * e μ := by
  rw [coordinate x k n T hp]
  simp
  rw [he.deriv]
  field_simp

theorem fermiMap_2 (k n : V) {T : ℝ} {p : ℝ → V} {x e a : V}
    (_hT : 0 < T) (hp : ContDiff ℝ 3 p) (_hx : p 0 = x) (_he : HasDerivAt p e 0)
    (_ha : HasDerivAt (deriv p) a 0) (t : ℝ) (μ : Fin 4) :
    partialDeriv 2 (fun y => fermiMap x k n T p y μ) ![t,0,0] =
      n μ := by
  rw [coordinate x k n T hp]
  simp

theorem fermiMap_00 (k n : V) {T : ℝ} {p : ℝ → V} {x e a : V}
    (_hT : 0 < T) (hp : ContDiff ℝ 3 p) (_hx : p 0 = x) (_he : HasDerivAt p e 0)
    (_ha : HasDerivAt (deriv p) a 0) (t : ℝ) (μ : Fin 4) :
    partialDeriv 0 (partialDeriv 0 (fun y => fermiMap x k n T p y μ)) ![t,0,0] =
      0 := by
  have h0 : partialDeriv 0 (fun y => fermiMap x k n T p y μ) =
      fun y => k μ + -(1 / T) * (p (T * y 1) μ - x μ) := by
    funext y
    simp [coordinate x k n T hp]
  let q : Q := ![t, 0, 0]
  have h := (((slope (hp.differentiable (by norm_num)) μ T (q 1)).sub_const (x μ)).const_mul
    (-(1/T))).const_add (k μ)
  rw [h0, partialDeriv_comp_coord_of_hasDerivAt 0 1 h]
  simp

theorem fermiMap_01 (k n : V) {T : ℝ} {p : ℝ → V} {x e a : V}
    (hT : 0 < T) (hp : ContDiff ℝ 3 p) (_hx : p 0 = x) (he : HasDerivAt p e 0)
    (_ha : HasDerivAt (deriv p) a 0) (t : ℝ) (μ : Fin 4) :
    partialDeriv 0 (partialDeriv 1 (fun y => fermiMap x k n T p y μ)) ![t,0,0] =
      -e μ := by
  have h1 : partialDeriv 1 (fun y => fermiMap x k n T p y μ) =
      fun y => (1 - y 0 / T) * (T * deriv p (T * y 1) μ) := by
    funext y
    simp [coordinate x k n T hp]
  let q : Q := ![t, 0, 0]
  have hv : Differentiable ℝ (deriv p) :=
    (show ContDiff ℝ 2 (deriv p) from ContDiff.deriv' (n := 2) hp).differentiable (by norm_num)
  have h := (slope hv μ T (q 1)).const_mul T
  rw [h1, block T 0 q h]
  simp [q, he.deriv]
  field_simp

theorem fermiMap_11 (k n : V) {T : ℝ} {p : ℝ → V} {x e a : V}
    (_hT : 0 < T) (hp : ContDiff ℝ 3 p) (_hx : p 0 = x) (_he : HasDerivAt p e 0)
    (ha : HasDerivAt (deriv p) a 0) (t : ℝ) (μ : Fin 4) :
    partialDeriv 1 (partialDeriv 1 (fun y => fermiMap x k n T p y μ)) ![t,0,0] =
      (1 - t / T) * T ^ 2 * a μ := by
  have h1 : partialDeriv 1 (fun y => fermiMap x k n T p y μ) =
      fun y => (1 - y 0 / T) * (T * deriv p (T * y 1) μ) := by
    funext y
    simp [coordinate x k n T hp]
  let q : Q := ![t, 0, 0]
  have hv : Differentiable ℝ (deriv p) :=
    (show ContDiff ℝ 2 (deriv p) from ContDiff.deriv' (n := 2) hp).differentiable (by norm_num)
  have h := (slope hv μ T (q 1)).const_mul T
  rw [h1, block T 1 q h]
  simp [q, ha.deriv]
  ring

end PseudoRiemannian.Penrose
