import PseudoRiemannian.Hypersurface.ADMNormalBasic

/-!
# Derivatives of the connection along the unnormalized ADM normal

Contracting the coordinate Riemann tensor with `v = ∂₀ − β` produces
a derivative of the shift when passing a spatial derivative through
the contraction. This term is needed for the Lie derivative of `K`.
-/

namespace PseudoRiemannian.ADMMetric

variable {m : ℕ} {s : ℝ} (adm : ADMMetric m s)

/-- Contraction of a list of coordinate components with `v = N n`. -/
noncomputable def alongNormal (x : Fin (m + 1) → ℝ) (f : Fin (m + 1) → ℝ) : ℝ :=
  f 0 - ∑ k : Fin m, adm.shift x k * f k.succ

private theorem alongNormal_sub (x : Fin (m + 1) → ℝ) (f g : Fin (m + 1) → ℝ) :
    adm.alongNormal x (fun μ => f μ - g μ) = adm.alongNormal x f - adm.alongNormal x g := by
  simp only [alongNormal, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem alongNormal_add (x : Fin (m + 1) → ℝ) (f g : Fin (m + 1) → ℝ) :
    adm.alongNormal x (fun μ => f μ + g μ) = adm.alongNormal x f + adm.alongNormal x g := by
  simp only [alongNormal, mul_add, Finset.sum_add_distrib]
  ring

private theorem alongNormal_sum_mul (x : Fin (m + 1) → ℝ)
    (f : Fin (m + 1) → Fin (m + 1) → ℝ) (g : Fin (m + 1) → ℝ) :
    adm.alongNormal x (fun μ => ∑ ρ, f μ ρ * g ρ) =
      ∑ ρ, adm.alongNormal x (fun μ => f μ ρ) * g ρ := by
  simp only [alongNormal, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun (k : Fin m) (ρ : Fin (m + 1)) =>
    adm.shift x k * (f k.succ ρ * g ρ))]

private theorem alongNormal_mul_sum (x : Fin (m + 1) → ℝ)
    (f : Fin (m + 1) → ℝ) (g : Fin (m + 1) → Fin (m + 1) → ℝ) :
    adm.alongNormal x (fun μ => ∑ ρ, f ρ * g μ ρ) =
      ∑ ρ, f ρ * adm.alongNormal x (fun μ => g μ ρ) := by
  simpa only [mul_comm] using adm.alongNormal_sum_mul x g f

local notation "Γ" => adm.toMetricField.christoffel

/-- Contract the defining formula for the Riemann tensor before taking derivatives
of the shift. -/
theorem riemann_normal_expand (x : Fin (m + 1) → ℝ) (i j : Fin m) :
    adm.alongNormal x (fun μ => adm.toMetricField.riemann 0 i.succ μ j.succ x) =
      adm.alongNormal x (fun μ => partialDeriv μ (Γ 0 j.succ i.succ) x) -
      adm.alongNormal x (fun μ => partialDeriv j.succ (Γ 0 μ i.succ) x) +
      (∑ ρ, adm.alongNormal x (fun μ => Γ 0 μ ρ x) * Γ ρ j.succ i.succ x) -
      ∑ ρ, Γ 0 j.succ ρ x * adm.alongNormal x (fun μ => Γ ρ μ i.succ x) := by
  unfold MetricField.riemann
  rw [alongNormal_sub, alongNormal_add, alongNormal_sub,
    alongNormal_sum_mul _ _ (fun μ ρ => Γ 0 μ ρ x) (fun ρ => Γ ρ j.succ i.succ x),
    alongNormal_mul_sum _ _ (fun ρ => Γ 0 j.succ ρ x) (fun μ ρ => Γ ρ μ i.succ x)]

/-- Differentiating `N Γ⁰_{ji} = −s Kᵢⱼ` along the unnormalized normal. -/
theorem normal_deriv_christoffel_spatial {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (i j : Fin m) :
    adm.N x * adm.alongNormal x (fun μ => partialDeriv μ (Γ 0 j.succ i.succ) x) +
      adm.alongNormal x (fun μ => partialDeriv μ adm.N x) * Γ 0 j.succ i.succ x =
      -s * adm.alongNormal x (fun μ => partialDeriv μ (adm.extCurv i j) x) := by
  have hg1 : adm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have h (μ : Fin (m + 1)) :
      partialDeriv μ adm.N x * Γ 0 j.succ i.succ x +
        adm.N x * partialDeriv μ (Γ 0 j.succ i.succ) x =
        -s * partialDeriv μ (adm.extCurv i j) x := by
    rw [← partialDeriv_mul μ (adm.differentiableAt_N hx le_rfl hg1)
      (adm.toMetricField.differentiableAt_christoffel hx hg _ _ _),
      ← partialDeriv_const_mul μ (-s) (adm.differentiableAt_extCurv hx hg i j)]
    refine partialDeriv_congr_on μ adm.isOpen_domain hx fun y hy => ?_
    rw [adm.adm_christoffel_0_ij hy hg1, adm.extCurv_symm hy j i]
    have := adm.N_ne_zero hy
    field_simp
  unfold alongNormal
  have haux :
      (∑ k : Fin m, adm.shift x k * partialDeriv k.succ adm.N x) * Γ 0 j.succ i.succ x +
      adm.N x * (∑ k : Fin m, adm.shift x k * partialDeriv k.succ (Γ 0 j.succ i.succ) x) =
      -s * (∑ k : Fin m, adm.shift x k * partialDeriv k.succ (adm.extCurv i j) x) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination adm.shift x k * h k.succ
  linear_combination h 0 - haux

/-- Spatial derivative of the normal contraction of the connection. The second
summand on the right comes from differentiating the shift inside `v`. -/
theorem spatial_deriv_christoffel_normal {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (i j : Fin m) :
    adm.N x * adm.alongNormal x (fun μ => partialDeriv j.succ (Γ 0 μ i.succ) x) +
      partialDeriv j.succ adm.N x * adm.alongNormal x (fun μ => Γ 0 μ i.succ x) =
      partialDeriv j.succ (partialDeriv i.succ adm.N) x -
        s * ∑ k : Fin m, adm.extCurv i k x * partialDeriv j.succ (fun y => adm.shift y k) x := by
  have hg1 : adm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  let A := fun y => adm.alongNormal y (fun μ => Γ 0 μ i.succ y)
  have dΓ := fun μ => adm.toMetricField.differentiableAt_christoffel hx hg 0 μ i.succ
  have dβ := adm.differentiableAt_shift hx le_rfl hg1
  have ds := DifferentiableAt.fun_sum (u := Finset.univ) (fun k _ => (dβ k).fun_mul (dΓ k.succ))
  have dA : DifferentiableAt ℝ A x := (dΓ 0).sub ds
  have hd : partialDeriv j.succ (fun y => adm.N y * A y) x =
      partialDeriv j.succ (partialDeriv i.succ adm.N) x := by
    refine partialDeriv_congr_on j.succ adm.isOpen_domain hx fun y hy => ?_
    unfold A alongNormal
    rw [adm.christoffel_shift_zero_adm hy hg1]
    have := adm.N_ne_zero hy
    field_simp
  rw [partialDeriv_mul _ (adm.differentiableAt_N hx le_rfl hg1) dA] at hd
  have hA : adm.N x * partialDeriv j.succ A x =
      adm.N x * adm.alongNormal x (fun μ => partialDeriv j.succ (Γ 0 μ i.succ) x) +
        s * ∑ k : Fin m, adm.extCurv i k x * partialDeriv j.succ (fun y => adm.shift y k) x := by
    unfold A alongNormal
    rw [partialDeriv_sub _ (dΓ 0) ds, partialDeriv_sum Finset.univ _ (fun k _ =>
      (dβ k).fun_mul (dΓ k.succ))]
    rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have rearr (a b c : ℝ) : a - b + c = a - (b - c) := by ring
    rw [rearr, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialDeriv_mul _ (dβ k) (dΓ k.succ), adm.adm_christoffel_0_ij hx hg1,
      adm.extCurv_symm hx k i]
    have := adm.N_ne_zero hx
    field_simp
    ring
  rw [hA] at hd
  unfold A at hd
  linarith

end PseudoRiemannian.ADMMetric
