import PseudoRiemannian.Matter.EnergyConditions.PenroseTransport

/-!
# Quadratic tube around a coordinate geodesic

A parallel frame with first column the curve velocity determines a transverse
polynomial of degree two. Its prescribed second jet cancels the connection
coefficients on the entire central line, including the mixed time derivatives.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

noncomputable section

/-- Parallel frame data on an open parameter set in one ambient chart.
The second coefficient is the negative connection contraction, evaluated
only along the curve. Its regularity is needed for the chart off the axis. -/
structure FermiJet (g : MetricField 4) where
  I : Set ℝ
  isOpen_I : IsOpen I
  c : ℝ → V
  inside : MapsTo c I g.domain
  E : ℝ → M
  H : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ
  regular_c : ∀ a, ContDiffOn ℝ 3 (fun t => c t a) I
  regular_E : ∀ a j, ContDiffOn ℝ 3 (fun t => E t a j) I
  regular_H : ∀ a i j, ContDiffOn ℝ 3 (fun t => H t a i j) I
  basis : ∀ t ∈ I, (E t).det ≠ 0
  velocity : ∀ t ∈ I, ∀ a, HasDerivAt (fun u => c u a) (E t a 0) t
  parallelFrame : ∀ t ∈ I, ∀ a j, HasDerivAt (fun u => E u a j) (H t a 0 j) t
  connection : ∀ t ∈ I, ∀ a i j, H t a i j =
    -(∑ b, ∑ d, E t b i * E t d j * g.christoffel a b d (c t))

namespace FermiJet

variable {g : MetricField 4} (F : FermiJet g)

def axis (t : ℝ) : V := Pi.single 0 t

@[simp] theorem axis_zero (t : ℝ) : axis t 0 = t := by simp [axis]

@[simp] theorem axis_succ (t : ℝ) (j : Fin 3) : axis t j.succ = 0 := by
  simp [axis]

def strip : Set V := {x | x 0 ∈ F.I}

theorem open_strip : IsOpen F.strip := F.isOpen_I.preimage (continuous_apply 0)

def tube (x : V) : V := fun a =>
  F.c (x 0) a + (∑ i : Fin 3, x i.succ * F.E (x 0) a i.succ) +
    (1/2 : ℝ) * ∑ i : Fin 3, x i.succ * ∑ j : Fin 3, x j.succ * F.H (x 0) a i.succ j.succ

@[simp] theorem tube_axis (t : ℝ) : F.tube (axis t) = F.c t := by
  ext a
  simp [tube]

theorem H_symm {t : ℝ} (ht : t ∈ F.I) (a i j : Fin 4) : F.H t a i j = F.H t a j i := by
  rw [F.connection t ht, F.connection t ht, Finset.sum_comm]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
  rw [g.christoffel_symm (F.inside ht) a b d, mul_comm (F.E t b i)]

private theorem proj3 {W : Set V} (i : Fin 4) : ContDiffOn ℝ 3 (fun x : V => x i) W :=
  (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).contDiffOn

theorem regular_tube : ContDiffOn ℝ 3 F.tube F.strip := by
  have h : MapsTo (fun x : V => x 0) F.strip F.I := fun _ h => h
  refine contDiffOn_pi.mpr fun a =>
    (((F.regular_c a).comp (proj3 0) h).add (ContDiffOn.sum fun i _ => ?_)).add
      (contDiffOn_const.mul (ContDiffOn.sum fun i _ => (proj3 i.succ).mul (ContDiffOn.sum fun j _ => ?_)))
  · exact (proj3 i.succ).mul ((F.regular_E a i.succ).comp (proj3 0) h)
  · exact (proj3 j.succ).mul
      ((F.regular_H a i.succ j.succ).comp (proj3 0) h)

private theorem transverse_const {f : ℝ → ℝ} {x : V} (j : Fin 3)
    (hf : DifferentiableAt ℝ f (x 0)) :
    partialDeriv j.succ (fun y => f (y 0)) x = 0 := by
  have hd : DifferentiableAt ℝ (fun y : V => y 0) x := differentiableAt_apply _ _
  change fderiv ℝ (f ∘ fun y : V => y 0) x (Pi.single j.succ 1) = 0
  rw [fderiv_comp x hf hd, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (x 0) (partialDeriv j.succ (fun y => y 0) x) = 0
  simp [partialDeriv_coord, Ne.symm j.succ_ne_zero]

private theorem coordDiff (x : V) (i : Fin 4) : DifferentiableAt ℝ (fun y : V => y i) x :=
  differentiableAt_apply _ _

private theorem alongDiff {f : ℝ → ℝ} {x : V} (hx : x ∈ F.strip)
    (hf : ContDiffOn ℝ 3 f F.I) : DifferentiableAt ℝ f (x 0) :=
  (hf.contDiffAt (F.isOpen_I.mem_nhds hx)).differentiableAt (by norm_num)

private theorem linearDiff {f : Fin 3 → ℝ → ℝ} {x : V} (hx : x ∈ F.strip)
    (hf : ∀ i, ContDiffOn ℝ 3 (f i) F.I) :
    DifferentiableAt ℝ (fun y : V => ∑ i, y i.succ * f i (y 0)) x := by
  exact DifferentiableAt.fun_sum fun i _ =>
    (coordDiff x i.succ).mul ((F.alongDiff hx (hf i)).comp x (coordDiff x 0))

private theorem linearDeriv {f : Fin 3 → ℝ → ℝ} {x : V} (hx : x ∈ F.strip)
    (hf : ∀ i, ContDiffOn ℝ 3 (f i) F.I) (j : Fin 3) :
    partialDeriv j.succ (fun y : V => ∑ i, y i.succ * f i (y 0)) x = f j (x 0) := by
  have hd (i : Fin 3) : DifferentiableAt ℝ (fun y : V => f i (y 0)) x :=
    (F.alongDiff hx (hf i)).comp x (coordDiff x 0)
  rw [partialDeriv_sum Finset.univ _ (fun i _ => (coordDiff x i.succ).fun_mul (hd i))]
  calc
    _ = ∑ i : Fin 3, if i = j then f i (x 0) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialDeriv_mul _ (coordDiff x i.succ) (hd i),
        partialDeriv_coord, transverse_const j (F.alongDiff hx (hf i))]
      simp [ite_mul]
    _ = _ := by simp

private theorem quadDiff {x : V} (hx : x ∈ F.strip) (a : Fin 4) :
    DifferentiableAt ℝ (fun y : V => ∑ i : Fin 3, y i.succ *
      ∑ j : Fin 3, y j.succ * F.H (y 0) a i.succ j.succ) x := by
  exact DifferentiableAt.fun_sum fun i _ => (coordDiff x i.succ).mul
    (F.linearDiff (f := fun j t => F.H t a i.succ j.succ) hx (fun j => F.regular_H _ _ _))

private theorem quadDeriv {x : V} (hx : x ∈ F.strip) (a : Fin 4) (k : Fin 3) :
    partialDeriv k.succ (fun y : V => ∑ i : Fin 3, y i.succ *
      ∑ j : Fin 3, y j.succ * F.H (y 0) a i.succ j.succ) x =
      (∑ j : Fin 3, x j.succ * F.H (x 0) a k.succ j.succ) +
      (∑ j : Fin 3, x j.succ * F.H (x 0) a k.succ j.succ) := by
  have hd (i : Fin 3) := F.linearDiff (f := fun j t => F.H t a i.succ j.succ)
    hx (fun j => F.regular_H _ _ _)
  rw [partialDeriv_sum Finset.univ _ (fun i _ => (coordDiff x i.succ).fun_mul (hd i))]
  calc
    _ = ∑ i : Fin 3, ((if i = k then
        (∑ j : Fin 3, x j.succ * F.H (x 0) a i.succ j.succ) else 0) +
          x i.succ * F.H (x 0) a k.succ i.succ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialDeriv_mul _ (coordDiff x i.succ) (hd i), partialDeriv_coord,
        F.linearDeriv (f := fun j t => F.H t a i.succ j.succ) hx
          (fun j => F.regular_H _ _ _) k, F.H_symm hx a i.succ k.succ]
      simp [ite_mul]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem transverse_jacobian {x : V} (hx : x ∈ F.strip) (a : Fin 4) (k : Fin 3) :
    jacobian F.tube x a k.succ = F.E (x 0) a k.succ +
      ∑ j : Fin 3, x j.succ * F.H (x 0) a k.succ j.succ := by
  have hc := F.alongDiff hx (F.regular_c a)
  have hl := F.linearDiff (f := fun j t => F.E t a j.succ) hx (fun j => F.regular_E _ _)
  have hd : DifferentiableAt ℝ (fun y : V => F.c (y 0) a) x := by
    change DifferentiableAt ℝ ((fun u => F.c u a) ∘ fun y : V => y 0) x
    exact hc.comp x (coordDiff x 0)
  unfold jacobian tube
  rw [partialDeriv_add _ (hd.fun_add hl)
        ((F.quadDiff hx a).const_mul (1/2 : ℝ)),
      partialDeriv_add _ hd hl,
      partialDeriv_const_mul _ _ (F.quadDiff hx a),
      transverse_const k hc,
      F.linearDeriv (f := fun j t => F.E t a j.succ) hx (fun j => F.regular_E _ _) k,
      F.quadDeriv hx a k]
  ring

theorem axis_mem {t : ℝ} (ht : t ∈ F.I) : axis t ∈ F.strip := by
  simpa [strip] using ht

theorem axis_hasDerivAt (t : ℝ) :
    HasDerivAt axis (Pi.single 0 1 : V) t := by
  have he : axis = (fun u : ℝ => u • (Pi.single 0 1 : V)) := by
    ext u a
    simp [axis, Pi.single_apply, mul_ite]
  rw [he]
  simpa using (hasDerivAt_id' t).smul_const (Pi.single 0 1 : V)

theorem axis_partial {f : V → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f (axis t)) :
    HasDerivAt (fun u => f (axis u)) (partialDeriv 0 f (axis t)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (axis_hasDerivAt t)

theorem jacobian_axis {t : ℝ} (ht : t ∈ F.I) : jacobian F.tube (axis t) = F.E t := by
  ext a j
  cases j using Fin.cases with
  | zero =>
    have h := axis_partial (((contDiffOn_pi.mp F.regular_tube a).contDiffAt
      (F.open_strip.mem_nhds (F.axis_mem ht))).differentiableAt (by norm_num))
    simp only [tube_axis] at h
    exact h.unique (F.velocity t ht a)
  | succ j =>
    rw [F.transverse_jacobian (F.axis_mem ht)]
    simp

theorem time_hessian {t : ℝ} (ht : t ∈ F.I) (a j : Fin 4) :
    partialDeriv 0 (fun x => jacobian F.tube x a j) (axis t) = F.H t a 0 j := by
  have hd : DifferentiableAt ℝ (fun x => jacobian F.tube x a j) (axis t) :=
    differentiableAt_partialDeriv j F.open_strip (F.axis_mem ht)
      (by norm_num) (contDiffOn_pi.mp F.regular_tube a)
  apply (axis_partial hd).unique
  apply (F.parallelFrame t ht a j).congr_of_eventuallyEq
  filter_upwards [F.isOpen_I.mem_nhds ht] with u hu
  rw [F.jacobian_axis hu]

private theorem transverse_hessian {t : ℝ} (ht : t ∈ F.I) (a : Fin 4) (i j : Fin 3) :
    partialDeriv i.succ (fun x => jacobian F.tube x a j.succ) (axis t) =
      F.H t a i.succ j.succ := by
  have hx := F.axis_mem ht
  have he : (fun x => jacobian F.tube x a j.succ) =ᶠ[𝓝 (axis t)]
      (fun x : V => F.E (x 0) a j.succ +
       ∑ k : Fin 3, x k.succ * F.H (x 0) a j.succ k.succ) := by
    filter_upwards [F.open_strip.mem_nhds hx] with y hy
    exact F.transverse_jacobian hy a j
  have hh := F.alongDiff hx (F.regular_E a j.succ)
  have hd : DifferentiableAt ℝ (fun y : V => F.E (y 0) a j.succ) (axis t) :=
    by
      change DifferentiableAt ℝ ((fun u => F.E u a j.succ) ∘ fun y : V => y 0) (axis t)
      exact hh.comp (axis t) (coordDiff (axis t) 0)
  have hl := F.linearDiff (f := fun k u => F.H u a j.succ k.succ)
    hx (fun k => F.regular_H _ _ _)
  rw [partialDeriv_congr_of_eventuallyEq _ he, partialDeriv_add _ hd hl, transverse_const i hh,
    F.linearDeriv (f := fun k u => F.H u a j.succ k.succ) hx
      (fun k => F.regular_H _ _ _) i, axis_zero, zero_add, F.H_symm ht]

theorem hessian_axis {t : ℝ} (ht : t ∈ F.I) (a i j : Fin 4) :
    partialDeriv i (fun x => jacobian F.tube x a j) (axis t) = F.H t a i j := by
  cases i using Fin.cases with
  | zero => exact F.time_hessian ht a j
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      rw [F.H_symm ht]
      exact (partialDeriv_comm i.succ 0 F.open_strip (F.axis_mem ht)
        ((contDiffOn_pi.mp F.regular_tube a).of_le (by norm_num))).trans (F.time_hessian ht a _)
    | succ j => exact F.transverse_hessian ht a i j

theorem pullback_zero (hg : g.IsSmooth 1) {W : Set V} (ho : IsOpen W)
    (hs : W ⊆ F.strip) (hm : MapsTo F.tube W g.domain)
    (hj : ∀ x ∈ W, (jacobian F.tube x).det ≠ 0)
    {t : ℝ} (ht : axis t ∈ W) (a i j : Fin 4) :
    (g.pullback F.tube W ho hm hj).christoffel a i j (axis t) = 0 := by
  have hi : t ∈ F.I := by simpa [strip] using hs ht
  rw [g.pullback_christoffel F.tube W ho hm hj ht hg
    ((F.regular_tube.mono hs).of_le (by norm_num))]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [F.hessian_axis hi, F.connection t hi, F.jacobian_axis hi, F.tube_axis,
    add_neg_cancel, mul_zero]

end FermiJet
end
end PseudoRiemannian.Penrose
