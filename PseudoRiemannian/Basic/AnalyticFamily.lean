import PseudoRiemannian.Basic.CurvatureDefs
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions

/-!
# Curvature of a jointly analytic family

A metric depending on a real parameter gives analytic curvature contractions at
every parameter and point where the entries are jointly analytic and the matrix
is nonsingular. Coordinate derivatives differentiate only in the second argument.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

variable {n : ℕ}

private theorem analyticAt_det_entries {m : ℕ} {A : (ℝ × (Fin n → ℝ)) → Matrix (Fin m) (Fin m) ℝ}
    {p : (ℝ × (Fin n → ℝ))} (ha : ∀ i j, AnalyticAt ℝ (fun z => A z i j) p) :
    AnalyticAt ℝ (fun z => (A z).det) p := by
  have hdet : (fun z => (A z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A z (σ i) i := by
    ext z
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  exact Finset.analyticAt_fun_prod Finset.univ fun i _ => ha (σ i) i

private theorem analyticAt_inverse_entries {m : ℕ} {A : (ℝ × (Fin n → ℝ)) → Matrix (Fin m) (Fin m) ℝ}
    {p : (ℝ × (Fin n → ℝ))} (ha : ∀ i j, AnalyticAt ℝ (fun z => A z i j) p) (hdet : (A p).det ≠ 0)
    (i j : Fin m) : AnalyticAt ℝ (fun z => (A z)⁻¹ i j) p := by
  have hi : (fun z => (A z)⁻¹ i j) = fun z => (A z).det⁻¹ *
      (Matrix.updateRow (A z) j (Pi.single (M := fun _ : Fin m => ℝ) i 1)).det := by
    ext z
    simp [Matrix.inv_def, smul_eq_mul, Matrix.adjugate_apply]
  rw [hi]
  refine ((analyticAt_det_entries ha).inv hdet).mul (analyticAt_det_entries fun k l => ?_)
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simpa only [Matrix.updateRow_ne hk] using ha k l

/-- Joint analyticity survives a coordinate derivative with fixed parameter. -/
theorem analyticAt_partialDeriv_family {f : ℝ → (Fin n → ℝ) → ℝ} {p : (ℝ × (Fin n → ℝ))}
    (hf : AnalyticAt ℝ (fun z : (ℝ × (Fin n → ℝ)) => f z.1 z.2) p) (i : Fin n) :
    AnalyticAt ℝ (fun z : (ℝ × (Fin n → ℝ)) => partialDeriv i (f z.1) z.2) p := by
  have h : ContDiffAt ℝ ω (Function.uncurry (fun z : (ℝ × (Fin n → ℝ)) => f z.1)) (p, p.2) := by
    exact (hf.contDiffAt (n := ω)).comp (p, p.2)
      ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  have hd : ContDiffAt ℝ ω (fun z : (ℝ × (Fin n → ℝ)) => fderiv ℝ (f z.1) z.2) p :=
    h.fderiv contDiffAt_snd (by simp)
  exact (hd.clm_apply (contDiffAt_const (c := Pi.single i (1 : ℝ)))).analyticAt

namespace MetricField

variable (g : ℝ → MetricField n) {p : (ℝ × (Fin n → ℝ))}
    (hv : ∀ i j, AnalyticAt ℝ (fun z : (ℝ × (Fin n → ℝ)) => (g z.1).val z.2 i j) p)
    (hx : p.2 ∈ (g p.1).domain)

include hv hx

theorem analyticAt_inv_family (i j : Fin n) :
    AnalyticAt ℝ (fun z : (ℝ × (Fin n → ℝ)) => (g z.1).inv z.2 i j) p :=
  analyticAt_inverse_entries (A := fun z : (ℝ × (Fin n → ℝ)) => (g z.1).val z.2) hv
    ((g p.1).det_ne_zero _ hx) i j

theorem analyticAt_christoffel_family (i j k : Fin n) :
    AnalyticAt ℝ (fun z : (ℝ × (Fin n → ℝ)) => (g z.1).christoffel i j k z.2) p := by
  have hd := fun a b c : Fin n => analyticAt_partialDeriv_family
    (f := fun t x => (g t).val x a b) (hv a b) c
  unfold christoffel christoffelLower
  refine Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_inv_family g hv hx i l).mul ?_
  exact analyticAt_const.mul (((hd k l j).add (hd j l k)).sub (hd j k l))

theorem analyticAt_riemann_family (i j k l : Fin n) :
    AnalyticAt ℝ (fun z : (ℝ × (Fin n → ℝ)) => (g z.1).riemann i j k l z.2) p := by
  have h := analyticAt_christoffel_family g hv hx
  have hd := fun a b c d : Fin n => analyticAt_partialDeriv_family
    (f := fun t => (g t).christoffel a b c) (h a b c) d
  unfold riemann
  exact (((hd i l j k).sub (hd i k j l)).add
    (Finset.analyticAt_fun_sum _ fun u _ => (h i k u).mul (h u l j))).sub
    (Finset.analyticAt_fun_sum _ fun u _ => (h i l u).mul (h u k j))

theorem analyticAt_ricci_family (i j : Fin n) :
    AnalyticAt ℝ (fun z : (ℝ × (Fin n → ℝ)) => (g z.1).ricci i j z.2) p := by
  unfold ricci
  exact Finset.analyticAt_fun_sum _ fun u _ => analyticAt_riemann_family g hv hx u i u j

theorem analyticAt_kretschmann_family :
    AnalyticAt ℝ (fun z : (ℝ × (Fin n → ℝ)) => (g z.1).kretschmann z.2) p := by
  have hi := analyticAt_inv_family g hv hx
  have hl (i j k l : Fin n) :
      AnalyticAt ℝ (fun z : (ℝ × (Fin n → ℝ)) => (g z.1).riemannLower i j k l z.2) p := by
    unfold riemannLower
    exact Finset.analyticAt_fun_sum _ fun u _ =>
      (hv i u).mul (analyticAt_riemann_family g hv hx u j k l)
  have hu (i j k l : Fin n) :
      AnalyticAt ℝ (fun z : (ℝ × (Fin n → ℝ)) => (g z.1).riemannUpper i j k l z.2) p := by
    unfold riemannUpper
    refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ =>
      Finset.analyticAt_fun_sum _ fun c _ => Finset.analyticAt_fun_sum _ fun d _ => ?_
    exact ((((hi i a).mul (hi j b)).mul (hi k c)).mul (hi l d)).mul (hl a b c d)
  unfold kretschmann
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    Finset.analyticAt_fun_sum _ fun k _ => Finset.analyticAt_fun_sum _ fun l _ => ?_
  exact (hu i j k l).mul (hl i j k l)

end MetricField
end PseudoRiemannian
