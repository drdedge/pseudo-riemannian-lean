import PseudoRiemannian.Frame.Equivalence
import PseudoRiemannian.Hypersurface.GaussCodazzi
import PseudoRiemannian.Integral.VolumeDivergence

/-!
# 4D Chern–Gauss–Bonnet identity on coordinate boxes

This file formalizes the 4-dimensional Chern–Gauss–Bonnet differential identity, its
transgression 3-form, the Myers–Chern boundary density in Gaussian normal coordinates,
and the integrated identity on coordinate boxes `Set.Icc a b ⊆ g.domain`, uniformly for
both Lorentzian (`s = -1`) and Riemannian (`s = +1`) signatures (`s ^ 2 = 1`):

* `MetricField.gaussBonnetDensity`: the 4D Gauss–Bonnet (Euler) scalar
  `𝒢 = R_{αβμν} R^{αβμν} - 4 R_{μν} R^{μν} + R²`.
* `leviCivita4` and `leviCivita3`: totally antisymmetric 4D and 3D Levi-Civita symbols.
* `OrthonormalCoframe.pfaffianDensity` and `pfaffianDensity_eq_det_mul_gaussBonnet`:
  the 4D Pfaffian coordinate density of the Cartan curvature 2-form equals
  `det(e) * 𝒢` (and `√|det g| * 𝒢` when `0 < det(e)`).
* `OrthonormalCoframe.chernTransgression` and `sum_partialDeriv_chernTransgression`:
  the Chern transgression 3-form (represented as a 4-vector density `J^μ`) satisfies
  `∑ μ, ∂_μ J^μ = pfaffianDensity`.
* `GaussianNormalMetric.myersTransgression`, `chernTransgression_zero_eq_myers`, and
  explicit Lorentzian (`s = -1`) and Riemannian (`s = +1`) corollaries.
* `OrthonormalCoframe.integral_chernGaussBonnet_box` and
  `OrthonormalCoframe.integral_volDensity_gaussBonnet_box`:
  the integrated 4D Chern–Gauss–Bonnet identity on coordinate boxes.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ### 1. 4D Gauss–Bonnet scalar density and volume density for orthonormal coframes -/

namespace MetricField

/-- The 4D Gauss–Bonnet (Euler) scalar curvature density:
`𝒢(x) = R_{αβμν} R^{αβμν} - 4 R_{μν} R^{μν} + R²`. -/
noncomputable def gaussBonnetDensity (g : MetricField 4) (x : Fin 4 → ℝ) : ℝ :=
  g.kretschmann x -
    4 * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      g.inv x μ α * g.inv x ν β * g.ricci μ ν x * g.ricci α β x) +
    (g.scalarCurvature x) ^ 2

end MetricField

namespace OrthonormalCoframe

/-- Determinant of `etaMatrix n s` equals `s`. -/
theorem det_etaMatrix (n : ℕ) (s : ℝ) : (etaMatrix n s).det = s := by
  unfold etaMatrix
  rw [Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

/-- Metric determinant in terms of an orthonormal coframe: `det g = s * (det e)^2`. -/
theorem det_metric_eq {n : ℕ} {g : MetricField (n + 1)} {s : ℝ}
    (e : OrthonormalCoframe n g s) {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) :
    (g.val x).det = s * (e.coframe x).det ^ 2 := by
  rw [e.metric_matrix_eq hx, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_etaMatrix]
  ring

/-- Volume density in terms of an orthonormal coframe: `√|det g| = |det e|`. -/
theorem volDensity_eq_abs_det {n : ℕ} {g : MetricField (n + 1)} {s : ℝ}
    (e : OrthonormalCoframe n g s) {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) :
    g.volDensity x = |(e.coframe x).det| := by
  unfold MetricField.volDensity
  rw [e.det_metric_eq hx, abs_mul]
  have hs_abs : |s| = 1 := by
    have hsq : |s| ^ 2 = 1 := by rw [sq_abs, e.hs]
    nlinarith [abs_nonneg s]
  rw [hs_abs, one_mul, abs_pow, Real.sqrt_sq (abs_nonneg _)]

/-- For an oriented orthonormal coframe (`0 < det e`), `det e = √|det g|`. -/
theorem det_eq_volDensity {n : ℕ} {g : MetricField (n + 1)} {s : ℝ}
    (e : OrthonormalCoframe n g s) {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (hpos : 0 < (e.coframe x).det) :
    (e.coframe x).det = g.volDensity x := by
  rw [e.volDensity_eq_abs_det hx, abs_of_pos hpos]

end OrthonormalCoframe

/-! ### 2. 4D and 3D Levi-Civita symbols -/

/-- The 4D Levi-Civita symbol `ε_{abcd} ∈ {-1, 0, 1}`: the sign of the permutation
`i ↦ ![a, b, c, d] i` if `(a, b, c, d)` are pairwise distinct, and `0` otherwise. -/
noncomputable def leviCivita4 (a b c d : Fin 4) : ℝ :=
  if h : Function.Bijective ![a, b, c, d] then
    (Equiv.Perm.sign (Equiv.ofBijective ![a, b, c, d] h) : ℝ)
  else 0

/-- The 3D Levi-Civita symbol `ε_{ijk} ∈ {-1, 0, 1}`: the sign of the permutation
`m ↦ ![i, j, k] m` if `(i, j, k)` are pairwise distinct, and `0` otherwise. -/
noncomputable def leviCivita3 (i j k : Fin 3) : ℝ :=
  if h : Function.Bijective ![i, j, k] then
    (Equiv.Perm.sign (Equiv.ofBijective ![i, j, k] h) : ℝ)
  else 0

private def fin4FunEquiv : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private def fin3FunEquiv : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 where
  toFun f := (f 0, f 1, f 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- `leviCivita4` evaluated on a permutation `π : Equiv.Perm (Fin 4)` equals `sign π`. -/
theorem leviCivita4_perm (π : Equiv.Perm (Fin 4)) :
    leviCivita4 (π 0) (π 1) (π 2) (π 3) = (Equiv.Perm.sign π : ℝ) := by
  have hf : ![π 0, π 1, π 2, π 3] = (π : Fin 4 → Fin 4) := by
    ext i; fin_cases i <;> rfl
  unfold leviCivita4
  rw [dite_eq_left (hf ▸ π.bijective)]
  have heq : Equiv.ofBijective ![π 0, π 1, π 2, π 3] (hf ▸ π.bijective) = π :=
    Equiv.ext fun i => congrFun hf i
  rw [heq]

/-- `leviCivita4 0 1 2 3 = 1`. -/
@[simp]
theorem leviCivita4_0123 : leviCivita4 0 1 2 3 = 1 := by
  simpa using leviCivita4_perm 1

/-- Permuting the 4 arguments of `leviCivita4` by `τ : Equiv.Perm (Fin 4)` multiplies by `sign τ`. -/
theorem leviCivita4_comp_perm (a b c d : Fin 4) (τ : Equiv.Perm (Fin 4)) :
    leviCivita4 (![a, b, c, d] (τ 0)) (![a, b, c, d] (τ 1))
      (![a, b, c, d] (τ 2)) (![a, b, c, d] (τ 3)) =
      (Equiv.Perm.sign τ : ℝ) * leviCivita4 a b c d := by
  have hvec : ![ ![a, b, c, d] (τ 0), ![a, b, c, d] (τ 1),
      ![a, b, c, d] (τ 2), ![a, b, c, d] (τ 3)] = ![a, b, c, d] ∘ τ := by
    ext i; fin_cases i <;> rfl
  unfold leviCivita4
  by_cases h : Function.Bijective ![a, b, c, d]
  · have h' : Function.Bijective (![a, b, c, d] ∘ τ) := h.comp τ.bijective
    rw [dite_eq_left (hvec ▸ h'), dite_eq_left h]
    have heq : Equiv.ofBijective _ (hvec ▸ h') =
        (Equiv.ofBijective ![a, b, c, d] h) * τ :=
      Equiv.ext fun i => congrFun hvec i
    rw [heq, map_mul, Units.val_mul, Int.cast_mul, mul_comm]
  · have h' : ¬ Function.Bijective (![a, b, c, d] ∘ τ) := by
      intro hc
      apply h
      have : ![a, b, c, d] = (![a, b, c, d] ∘ τ) ∘ τ.symm := by ext i; simp
      rw [this]
      exact hc.comp τ.symm.bijective
    rw [dite_eq_right (hvec ▸ h'), dite_eq_right h, mul_zero]

/-- Swapping the first two arguments of `leviCivita4` negates it. -/
theorem leviCivita4_swap01 (a b c d : Fin 4) :
    leviCivita4 b a c d = -leviCivita4 a b c d := by
  have h := leviCivita4_comp_perm a b c d (Equiv.swap 0 1)
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]; norm_num
  have h2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have h3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  simpa [hsign, h2, h3] using h

/-- Swapping the middle two arguments of `leviCivita4` negates it. -/
theorem leviCivita4_swap12 (a b c d : Fin 4) :
    leviCivita4 a c b d = -leviCivita4 a b c d := by
  have h := leviCivita4_comp_perm a b c d (Equiv.swap 1 2)
  have hsign : (Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 2) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]; norm_num
  have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  simpa [hsign, h0, h3] using h

/-- Swapping the last two arguments of `leviCivita4` negates it. -/
theorem leviCivita4_swap23 (a b c d : Fin 4) :
    leviCivita4 a b d c = -leviCivita4 a b c d := by
  have h := leviCivita4_comp_perm a b c d (Equiv.swap 2 3)
  have hsign : (Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]; norm_num
  have h0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have h1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  simpa [hsign, h0, h1] using h

/-- Swapping arguments 0 and 2 of `leviCivita4` negates it. -/
theorem leviCivita4_swap02 (a b c d : Fin 4) :
    leviCivita4 c b a d = -leviCivita4 a b c d := by
  have h := leviCivita4_comp_perm a b c d (Equiv.swap 0 2)
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 2) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]; norm_num
  have h1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
  have h3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
  simpa [hsign, h1, h3] using h

/-- Swapping the first pair `(a, b)` with the second pair `(c, d)` preserves `leviCivita4`. -/
theorem leviCivita4_swap_pairs (a b c d : Fin 4) :
    leviCivita4 c d a b = leviCivita4 a b c d := by
  rw [leviCivita4_swap02, leviCivita4_swap12, leviCivita4_swap23, leviCivita4_swap12]
  ring

/-- `leviCivita4` vanishes if any two of its arguments coincide. -/
theorem leviCivita4_eq_zero_of_eq {a b c d : Fin 4} {i j : Fin 4} (hij : i ≠ j)
    (heq : ![a, b, c, d] i = ![a, b, c, d] j) :
    leviCivita4 a b c d = 0 := by
  unfold leviCivita4
  rw [dite_eq_right]
  intro hbij
  exact hij (hbij.1 heq)

/-- Contracting a 4-index function against `leviCivita4` equals the signed sum over `Perm (Fin 4)`. -/
theorem sum_leviCivita4_mul (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4, leviCivita4 p q r t * F p q r t =
      ∑ π : Equiv.Perm (Fin 4), (Equiv.Perm.sign π : ℝ) * F (π 0) (π 1) (π 2) (π 3) := by
  let g : (Fin 4 → Fin 4) → ℝ := fun f =>
    leviCivita4 (f 0) (f 1) (f 2) (f 3) * F (f 0) (f 1) (f 2) (f 3)
  have h1 : ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
        leviCivita4 p q r t * F p q r t =
      ∑ f : Fin 4 → Fin 4, g f := by
    symm
    rw [Fintype.sum_equiv fin4FunEquiv g (fun x => leviCivita4 x.1 x.2.1 x.2.2.1 x.2.2.2 *
        F x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
  rw [h1]
  classical
  have hsupp : ∑ f : Fin 4 → Fin 4, g f =
      ∑ f ∈ Finset.univ.filter (fun f : Fin 4 → Fin 4 => Function.Bijective f), g f := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hvec : ![f 0, f 1, f 2, f 3] = f := by ext i; fin_cases i <;> rfl
    simp only [g, leviCivita4, hvec, dite_eq_right hf, zero_mul]
  rw [hsupp]
  symm
  refine Finset.sum_nbij (fun π : Equiv.Perm (Fin 4) => (π : Fin 4 → Fin 4)) ?_ ?_ ?_ ?_
  · intro π _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact π.bijective
  · intro π₁ _ π₂ _ h
    exact DFunLike.coe_injective h
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact ⟨Equiv.ofBijective f hf, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro π _
    simp only [g, leviCivita4_perm]

/-- Contracting `leviCivita4 a b c d * leviCivita4 p q r t` against `F p q r t` equals
the signed sum over `σ : Equiv.Perm (Fin 4)` permuting `![a, b, c, d]`. -/
theorem sum_leviCivita4_mul_leviCivita4 (a b c d : Fin 4)
    (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
        leviCivita4 a b c d * leviCivita4 p q r t * F p q r t =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        F (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1))
          (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) := by
  by_cases h : Function.Bijective ![a, b, c, d]
  · let π : Equiv.Perm (Fin 4) := Equiv.ofBijective ![a, b, c, d] h
    have hπ : ∀ i : Fin 4, π i = ![a, b, c, d] i := fun _ => rfl
    have hlc : leviCivita4 a b c d = (Equiv.Perm.sign π : ℝ) := by
      unfold leviCivita4
      rw [dite_eq_left h]
    rw [hlc]
    have hmul : ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
          (Equiv.Perm.sign π : ℝ) * leviCivita4 p q r t * F p q r t =
        (Equiv.Perm.sign π : ℝ) * ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
          leviCivita4 p q r t * F p q r t := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hmul, sum_leviCivita4_mul F, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft π).symm _ _ fun τ => ?_
    simp only [Equiv.mulLeft_symm_apply, Equiv.Perm.coe_mul, Function.comp_apply, ← hπ]
    rw [map_mul, map_inv, Units.val_mul, Int.cast_mul]
    have hinv : ((Equiv.Perm.sign π)⁻¹ : ℤˣ) = Equiv.Perm.sign π := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> simp [h1]
    rw [hinv]
    have hcancel : ∀ i : Fin 4, π (π⁻¹ (τ i)) = τ i := fun i => by simp
    simp only [hcancel]
    ring
  · have h0 : leviCivita4 a b c d = 0 := by unfold leviCivita4; rw [dite_eq_right h]
    simp only [h0, zero_mul, Finset.sum_const_zero]
    have hnot_inj : ¬ Function.Injective ![a, b, c, d] :=
      fun hinj => h ((Finite.injective_iff_bijective).mp hinj)
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, heq, hij⟩
    let sw : Equiv.Perm (Fin 4) := Equiv.swap i j
    have hsw_apply : ∀ k : Fin 4, ![a, b, c, d] (sw k) = ![a, b, c, d] k := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [sw, heq]
      · by_cases hkj : k = j
        · subst hkj; simp [sw, heq]
        · simp [sw, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hneg : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          F (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1))
            (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) =
        - ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          F (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1))
            (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft sw) _ _ fun σ => ?_
      change (Equiv.Perm.sign σ : ℝ) *
          F (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1))
            (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) =
        -((Equiv.Perm.sign (sw * σ) : ℝ) *
          F (![a, b, c, d] (sw (σ 0))) (![a, b, c, d] (sw (σ 1)))
            (![a, b, c, d] (sw (σ 2))) (![a, b, c, d] (sw (σ 3))))
      simp only [hsw_apply, map_mul, Units.val_mul, Int.cast_mul]
      rw [show Equiv.Perm.sign sw = -1 from Equiv.Perm.sign_swap hij]
      norm_num
    linarith

/-- Determinant identity for the 4D Levi-Civita symbol:
`∑ μ ν ρ σ, ε_{μνρσ} A_{pμ} A_{qν} A_{rρ} A_{tσ} = ε_{pqrt} * det A`. -/
theorem sum_leviCivita4_matrix_mul (A : Matrix (Fin 4) (Fin 4) ℝ) (p q r t : Fin 4) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * A p μ * A q ν * A r ρ * A t σ =
      leviCivita4 p q r t * A.det := by
  have h1 : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * A p μ * A q ν * A r ρ * A t σ =
      ∑ π : Equiv.Perm (Fin 4), (Equiv.Perm.sign π : ℝ) *
        (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3)) := by
    have hmul : ∀ μ ν ρ σ : Fin 4,
        leviCivita4 μ ν ρ σ * A p μ * A q ν * A r ρ * A t σ =
        leviCivita4 μ ν ρ σ * (A p μ * A q ν * A r ρ * A t σ) := fun _ _ _ _ => by ring
    simp_rw [hmul]
    exact sum_leviCivita4_mul (fun μ ν ρ σ => A p μ * A q ν * A r ρ * A t σ)
  rw [h1]
  by_cases h : Function.Bijective ![p, q, r, t]
  · let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![p, q, r, t] h
    have hτ0 : τ 0 = p := rfl
    have hτ1 : τ 1 = q := rfl
    have hτ2 : τ 2 = r := rfl
    have hτ3 : τ 3 = t := rfl
    have hlc : leviCivita4 p q r t = (Equiv.Perm.sign τ : ℝ) := by
      unfold leviCivita4; rw [dite_eq_left h]
    rw [hlc, ← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight τ.symm) _ _ fun π => ?_
    change (Equiv.Perm.sign π : ℝ) * (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3)) =
      (Equiv.Perm.sign τ : ℝ) *
        (Equiv.Perm.sign (π * τ⁻¹) • ∏ i : Fin 4, A i ((π * τ⁻¹) i))
    rw [Units.smul_def, zsmul_eq_mul, map_mul, map_inv, Units.val_mul, Int.cast_mul]
    have hinv : ((Equiv.Perm.sign τ)⁻¹ : ℤˣ) = Equiv.Perm.sign τ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;> simp [h1]
    rw [hinv]
    have hprod : ∏ i : Fin 4, A i ((π * τ⁻¹) i) =
        A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3) := by
      rw [← Fintype.prod_equiv τ (fun j => A (τ j) (π j)) (fun i => A i ((π * τ⁻¹) i))
          (fun j => by simp)]
      rw [Fin.prod_univ_four, hτ0, hτ1, hτ2, hτ3]
    rw [hprod]
    have hsq : (Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign τ : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;> simp [h1]
    calc
      (Equiv.Perm.sign π : ℝ) * (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3))
        = (Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            ((Equiv.Perm.sign π : ℝ) * (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3))) := by
          rw [hsq, one_mul]
      _ = (Equiv.Perm.sign τ : ℝ) * ((Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3))) := by ring
  · have h0 : leviCivita4 p q r t = 0 := by unfold leviCivita4; rw [dite_eq_right h]
    rw [h0, zero_mul]
    have hnot_inj : ¬ Function.Injective ![p, q, r, t] :=
      fun hinj => h ((Finite.injective_iff_bijective).mp hinj)
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, heq, hij⟩
    let sw : Equiv.Perm (Fin 4) := Equiv.swap i j
    have hprod_eq : ∀ π : Equiv.Perm (Fin 4),
        A p (π (sw 0)) * A q (π (sw 1)) * A r (π (sw 2)) * A t (π (sw 3)) =
        A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3) := by
      intro π
      have hsw : ∀ k : Fin 4, ![p, q, r, t] (sw k) = ![p, q, r, t] k := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [sw, heq]
        · by_cases hkj : k = j
          · subst hkj; simp [sw, heq]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne hki hkj]
      calc
        A p (π (sw 0)) * A q (π (sw 1)) * A r (π (sw 2)) * A t (π (sw 3))
          = ∏ k : Fin 4, A (![p, q, r, t] k) (π (sw k)) := by
            rw [Fin.prod_univ_four]; rfl
        _ = ∏ k : Fin 4, A (![p, q, r, t] (sw k)) (π (sw k)) := by
            refine Finset.prod_congr rfl fun k _ => by rw [hsw k]
        _ = ∏ k : Fin 4, A (![p, q, r, t] k) (π k) :=
            Fintype.prod_equiv sw _ _ (fun _ => rfl)
        _ = A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3) := by
            rw [Fin.prod_univ_four]; rfl
    have hneg : ∑ π : Equiv.Perm (Fin 4), (Equiv.Perm.sign π : ℝ) *
          (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3)) =
        - ∑ π : Equiv.Perm (Fin 4), (Equiv.Perm.sign π : ℝ) *
          (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3)) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun π => ?_
      change (Equiv.Perm.sign π : ℝ) * (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3)) =
        -((Equiv.Perm.sign (π * sw) : ℝ) *
          (A p (π (sw 0)) * A q (π (sw 1)) * A r (π (sw 2)) * A t (π (sw 3))))
      rw [hprod_eq π, map_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.sign_swap hij]
      norm_num
    linarith

/-! ### 3. 4D Pfaffian density and Theorem 1 (`pfaffianDensity_eq_det_mul_gaussBonnet`) -/

namespace OrthonormalCoframe

/-- The 4D Pfaffian coordinate density of the Cartan curvature 2-form for an orthonormal coframe
`e : OrthonormalCoframe 3 g s`:
`Pf(Ω) = (1 / 4) * ∑ ε_{abcd} ε_{μνρσ} Ω^{ab}_{μν} Ω^{cd}_{ρσ}`,
where `Ω^{ab}_{μν} = η_b Ω^a_{bμν}`. -/
noncomputable def pfaffianDensity {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (x : Fin 4 → ℝ) : ℝ :=
  (1 / 4 : ℝ) *
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
          (sigDiag 3 s b * e.curvForm a b μ ν x) *
          (sigDiag 3 s d * e.curvForm c d ρ σ x)

private theorem sum_comm_4_1 {α β : Type*} [Fintype α] [Fintype β]
    (F : α → α → α → α → β → ℝ) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, ∑ σ : β, F a b c d σ) =
    (∑ σ : β, ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, F a b c d σ) := by
  trans (∑ a : α, ∑ b : α, ∑ c : α, ∑ σ : β, ∑ d : α, F a b c d σ)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  trans (∑ a : α, ∑ b : α, ∑ σ : β, ∑ c : α, ∑ d : α, F a b c d σ)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  trans (∑ a : α, ∑ σ : β, ∑ b : α, ∑ c : α, ∑ d : α, F a b c d σ)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  exact Finset.sum_comm

private theorem sum_comm_4_4 {α : Type*} [Fintype α]
    (F : α → α → α → α → α → α → α → α → ℝ) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, ∑ p : α, ∑ q : α, ∑ r : α, ∑ t : α,
      F a b c d p q r t) =
    (∑ p : α, ∑ q : α, ∑ r : α, ∑ t : α, ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,
      F a b c d p q r t) := by
  trans (∑ a : α, ∑ b : α, ∑ c : α, ∑ p : α, ∑ q : α, ∑ r : α, ∑ t : α, ∑ d : α,
      F a b c d p q r t)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => (sum_comm_4_1 _).symm
  trans (∑ a : α, ∑ b : α, ∑ p : α, ∑ q : α, ∑ r : α, ∑ t : α, ∑ c : α, ∑ d : α,
      F a b c d p q r t)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (sum_comm_4_1 _).symm
  trans (∑ a : α, ∑ p : α, ∑ q : α, ∑ r : α, ∑ t : α, ∑ b : α, ∑ c : α, ∑ d : α,
      F a b c d p q r t)
  · exact Finset.sum_congr rfl fun _ _ => (sum_comm_4_1 _).symm
  exact (sum_comm_4_1 _).symm

/-- Summing a function of `(σ 0, σ 1)` over all `σ : Equiv.Perm (Fin 4)` equals
`2 * ∑ p, ∑ q, if p ≠ q then f p q else 0`. -/
private theorem sum_perm_fin4_pair (f : Fin 4 → Fin 4 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), f (σ 0) (σ 1) =
      2 * ∑ p : Fin 4, ∑ q : Fin 4, if p ≠ q then f p q else 0 := by
  have hsq : ∀ σ : Equiv.Perm (Fin 4),
      f (σ 0) (σ 1) = (Equiv.Perm.sign σ : ℝ) * ((Equiv.Perm.sign σ : ℝ) * f (σ 0) (σ 1)) := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  have h1 : ∑ σ : Equiv.Perm (Fin 4), f (σ 0) (σ 1) =
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
        leviCivita4 p q r t * (leviCivita4 p q r t * f p q) := by
    rw [sum_leviCivita4_mul (fun p q r t => leviCivita4 p q r t * f p q)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [leviCivita4_perm σ]
    exact hsq σ
  rw [h1]
  have hlc_sq : ∀ p q r t : Fin 4,
      leviCivita4 p q r t * (leviCivita4 p q r t * f p q) =
        (if p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t ∧ r ≠ t then (1 : ℝ) else 0) * f p q := by
    intro p q r t
    by_cases hbij : Function.Bijective ![p, q, r, t]
    · have hdist : p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t ∧ r ≠ t := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · exact absurd (hbij.1 (show ![p, q, r, t] 0 = ![p, q, r, t] 1 from h)) (by decide)
        · exact absurd (hbij.1 (show ![p, q, r, t] 0 = ![p, q, r, t] 2 from h)) (by decide)
        · exact absurd (hbij.1 (show ![p, q, r, t] 0 = ![p, q, r, t] 3 from h)) (by decide)
        · exact absurd (hbij.1 (show ![p, q, r, t] 1 = ![p, q, r, t] 2 from h)) (by decide)
        · exact absurd (hbij.1 (show ![p, q, r, t] 1 = ![p, q, r, t] 3 from h)) (by decide)
        · exact absurd (hbij.1 (show ![p, q, r, t] 2 = ![p, q, r, t] 3 from h)) (by decide)
      have hlc : leviCivita4 p q r t * leviCivita4 p q r t = 1 := by
        unfold leviCivita4; rw [dite_eq_left hbij]
        rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective ![p, q, r, t] hbij)) with h | h <;> simp [h]
      rw [ite_eq_left hdist, one_mul, ← mul_assoc, hlc, one_mul]
    · have hnot : ¬(p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t ∧ r ≠ t) := by
        rintro ⟨hpq, hpr, hpt, hqr, hqt, hrt⟩
        apply hbij
        rw [← Finite.injective_iff_bijective]
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first | rfl | exact absurd hij hpq | exact absurd hij hpr | exact absurd hij hpt |
                  exact absurd hij hqr | exact absurd hij hqt | exact absurd hij hrt |
                  exact absurd hij.symm hpq | exact absurd hij.symm hpr | exact absurd hij.symm hpt |
                  exact absurd hij.symm hqr | exact absurd hij.symm hqt | exact absurd hij.symm hrt
      have hlc : leviCivita4 p q r t = 0 := by unfold leviCivita4; rw [dite_eq_right hbij]
      rw [ite_eq_right hnot, zero_mul, hlc, zero_mul]
  simp_rw [hlc_sq, ← Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hcount : (∑ r : Fin 4, ∑ t : Fin 4,
      if p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t ∧ r ≠ t then (1 : ℝ) else 0) =
      if p ≠ q then 2 else 0 := by
    fin_cases p <;> fin_cases q <;> simp only [Fin.sum_univ_four] <;> norm_num
  rw [hcount]
  split_ifs <;> ring

/-- Pure 4D algebraic curvature identity: for any `(0, 4)` tensor `R` on `Fin 4` with the
algebraic Riemann symmetries (antisymmetry in each pair and pair symmetry) and diagonal
metric `η`,
`(1 / 4) * ∑ ε_{abcd} ε_{pqrt} (η_a η_b R_{abpq}) (η_c η_d R_{cdrt}) = K - 4 Ric² + R²`. -/
private theorem pfaffian_frame_algebra (η : Fin 4 → ℝ) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ a b c d, R a b c d = -R b a c d)
    (h2 : ∀ a b c d, R a b c d = -R a b d c)
    (h3 : ∀ a b c d, R a b c d = R c d a b) :
    (1 / 4 : ℝ) *
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
          leviCivita4 a b c d * leviCivita4 p q r t *
            (η a * η b * R a b p q) * (η c * η d * R c d r t) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        η a * η b * η c * η d * R a b c d * R a b c d) -
      4 * (∑ b : Fin 4, ∑ d : Fin 4, η b * η d *
        (∑ a : Fin 4, η a * R a b a d) * (∑ c : Fin 4, η c * R c b c d)) +
      (∑ a : Fin 4, ∑ b : Fin 4, η a * η b * R a b a b) ^ 2 := by
  let T : Equiv.Perm (Fin 4) → ℝ := fun σ =>
    (Equiv.Perm.sign σ : ℝ) *
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        η a * η b * η c * η d *
          R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
          R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3))
  have hstep1 :
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
          leviCivita4 a b c d * leviCivita4 p q r t *
            (η a * η b * R a b p q) * (η c * η d * R c d r t) =
      ∑ σ : Equiv.Perm (Fin 4), T σ := by
    have hinner : ∀ a b c d : Fin 4,
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
          leviCivita4 a b c d * leviCivita4 p q r t *
            (η a * η b * R a b p q) * (η c * η d * R c d r t) =
        ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          (η a * η b * η c * η d *
            R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
            R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3))) := by
      intro a b c d
      have hre : ∀ p q r t : Fin 4,
          leviCivita4 a b c d * leviCivita4 p q r t *
            (η a * η b * R a b p q) * (η c * η d * R c d r t) =
          leviCivita4 a b c d * leviCivita4 p q r t *
            (η a * η b * η c * η d * R a b p q * R c d r t) := fun _ _ _ _ => by ring
      simp_rw [hre]
      exact sum_leviCivita4_mul_leviCivita4 a b c d
        (fun p q r t => η a * η b * η c * η d * R a b p q * R c d r t)
    simp_rw [hinner]
    rw [sum_comm_4_1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [T, Finset.mul_sum]
  rw [hstep1]
  -- Symmetry lemmas for `T`
  have hvec0 : ∀ a b c d : Fin 4, ![a, b, c, d] 0 = a := fun _ _ _ _ => rfl
  have hvec1 : ∀ a b c d : Fin 4, ![a, b, c, d] 1 = b := fun _ _ _ _ => rfl
  have hvec2 : ∀ a b c d : Fin 4, ![a, b, c, d] 2 = c := fun _ _ _ _ => rfl
  have hvec3 : ∀ a b c d : Fin 4, ![a, b, c, d] 3 = d := fun _ _ _ _ => rfl
  let sw01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let sw23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hT_r01 : ∀ σ : Equiv.Perm (Fin 4), T (σ * sw01) = T σ := by
    intro σ
    simp only [T, sw01, map_mul, Units.val_mul, Int.cast_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
    have hsw : ∀ a b c d : Fin 4,
        R a b (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 0))
              (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 1)) *
        R c d (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 2))
              (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 3)) =
        -(R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
          R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3))) := by
      intro a b c d
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
      rw [h2 a b (![a, b, c, d] (σ 1)) (![a, b, c, d] (σ 0))]
      ring
    have hsum : ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 0))
                  (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 1)) *
            R c d (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 2))
                  (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 3)) =
        - ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
            R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) := by
      simp_rw [mul_assoc, hsw, mul_neg, Finset.sum_neg_distrib]
    rw [hsum]; norm_num
  have hT_r23 : ∀ σ : Equiv.Perm (Fin 4), T (σ * sw23) = T σ := by
    intro σ
    simp only [T, sw23, map_mul, Units.val_mul, Int.cast_mul,
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
    have hsw : ∀ a b c d : Fin 4,
        R a b (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 0))
              (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 1)) *
        R c d (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 2))
              (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 3)) =
        -(R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
          R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3))) := by
      intro a b c d
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
      rw [h2 c d (![a, b, c, d] (σ 3)) (![a, b, c, d] (σ 2))]
      ring
    have hsum : ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 0))
                  (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 1)) *
            R c d (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 2))
                  (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 3)) =
        - ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
            R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) := by
      simp_rw [mul_assoc, hsw, mul_neg, Finset.sum_neg_distrib]
    rw [hsum]; norm_num
  have hT_l01 : ∀ σ : Equiv.Perm (Fin 4), T (sw01 * σ) = T σ := by
    intro σ
    simp only [T, sw01, map_mul, Units.val_mul, Int.cast_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
    have hvec : ∀ a b c d k : Fin 4,
        ![a, b, c, d] (Equiv.swap (0 : Fin 4) 1 k) = ![b, a, c, d] k := by
      intro a b c d k; fin_cases k <;> rfl
    have hsum : ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] ((Equiv.swap (0 : Fin 4) 1 * σ) 0))
                  (![a, b, c, d] ((Equiv.swap (0 : Fin 4) 1 * σ) 1)) *
            R c d (![a, b, c, d] ((Equiv.swap (0 : Fin 4) 1 * σ) 2))
                  (![a, b, c, d] ((Equiv.swap (0 : Fin 4) 1 * σ) 3)) =
        - ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
            R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hvec]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [h1 b a (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1))]
      ring
    rw [hsum]; norm_num
  have hT_l23 : ∀ σ : Equiv.Perm (Fin 4), T (sw23 * σ) = T σ := by
    intro σ
    simp only [T, sw23, map_mul, Units.val_mul, Int.cast_mul,
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
    have hvec : ∀ a b c d k : Fin 4,
        ![a, b, c, d] (Equiv.swap (2 : Fin 4) 3 k) = ![a, b, d, c] k := by
      intro a b c d k; fin_cases k <;> rfl
    have hsum : ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] ((Equiv.swap (2 : Fin 4) 3 * σ) 0))
                  (![a, b, c, d] ((Equiv.swap (2 : Fin 4) 3 * σ) 1)) *
            R c d (![a, b, c, d] ((Equiv.swap (2 : Fin 4) 3 * σ) 2))
                  (![a, b, c, d] ((Equiv.swap (2 : Fin 4) 3 * σ) 3)) =
        - ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
            R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hvec]
      refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_comm) ?_
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [h1 d c (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3))]
      ring
    rw [hsum]; norm_num
  -- Evaluate the 3 canonical permutations
  let R2 : ℝ := (∑ a : Fin 4, ∑ b : Fin 4, η a * η b * R a b a b) ^ 2
  let K : ℝ := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    η a * η b * η c * η d * R a b c d * R a b c d
  let Ric2 : ℝ := ∑ b : Fin 4, ∑ d : Fin 4, η b * η d *
    (∑ a : Fin 4, η a * R a b a d) * (∑ c : Fin 4, η c * R c b c d)
  have hT_id : T 1 = R2 := by
    simp only [T, map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq,
      hvec0, hvec1, hvec2, hvec3, R2, sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  let pK : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hT_K : T pK = K := by
    have hsign : (Equiv.Perm.sign pK : ℝ) = 1 := by
      simp [pK, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]
    have hp0 : pK 0 = 2 := by decide
    have hp1 : pK 1 = 3 := by decide
    have hp2 : pK 2 = 0 := by decide
    have hp3 : pK 3 = 1 := by decide
    simp only [T, hsign, one_mul, hp0, hp1, hp2, hp3, hvec0, hvec1, hvec2, hvec3, K]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
        rw [h3 c d a b]
  let pRic : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hT_Ric : T pRic = -Ric2 := by
    have hsign : (Equiv.Perm.sign pRic : ℝ) = -1 := by
      rw [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]; norm_num
    have hp0 : pRic 0 = 0 := by decide
    have hp1 : pRic 1 = 2 := by decide
    have hp2 : pRic 2 = 1 := by decide
    have hp3 : pRic 3 = 3 := by decide
    simp only [T, hsign, neg_one_mul, hp0, hp1, hp2, hp3, hvec0, hvec1, hvec2, hvec3, Ric2]
    rw [neg_inj]
    calc
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d * R a b a c * R c d b d
        = ∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, ∑ d : Fin 4,
            η a * η b * η c * η d * R a b a c * R d c d b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun d _ => ?_
          rw [h1 c d b d, h2 d c b d]; ring
      _ = ∑ b : Fin 4, ∑ c : Fin 4, η b * η c *
            (∑ a : Fin 4, η a * R a b a c) * (∑ d : Fin 4, η d * R d b d c) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [show η b * η c * (∑ a : Fin 4, η a * R a b a c) =
                ∑ a : Fin 4, η b * η c * (η a * R a b a c) from Finset.mul_sum ..,
              Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [h3 d c d b]; ring
  -- Classify all 24 permutations into the 3 orbits using the 4 swap symmetries
  have hT_val : ∀ σ : Equiv.Perm (Fin 4),
      T σ = if (σ 0 < 2 ∧ σ 1 < 2) then R2
            else if (2 ≤ σ 0 ∧ 2 ≤ σ 1) then K
            else -Ric2 := by
    intro σ
    have hnorm : ∀ τ : Equiv.Perm (Fin 4),
        (τ 0 < τ 1 → τ 2 < τ 3 →
          T τ = if (τ 0 < 2 ∧ τ 1 < 2) then R2
                else if (2 ≤ τ 0 ∧ 2 ≤ τ 1) then K
                else -Ric2) := by
      intro τ h01 h23
      have hne02 : τ 0 ≠ τ 2 := fun h => by have := τ.injective h; omega
      have hne03 : τ 0 ≠ τ 3 := fun h => by have := τ.injective h; omega
      have hne12 : τ 1 ≠ τ 2 := fun h => by have := τ.injective h; omega
      have hne13 : τ 1 ≠ τ 3 := fun h => by have := τ.injective h; omega
      have hcases :
          τ = 1 ∨ τ = pK ∨ τ = pRic ∨ τ = sw23 * pRic ∨
          τ = sw01 * pRic ∨ τ = sw01 * (sw23 * pRic) := by
        generalize h0 : τ 0 = v0 at h01 hne02 hne03
        generalize h1 : τ 1 = v1 at h01 hne12 hne13
        generalize h2 : τ 2 = v2 at h23 hne02 hne12
        generalize h3 : τ 3 = v3 at h23 hne03 hne13
        fin_cases v0 <;> fin_cases v1
        all_goals try exact absurd h01 (by decide)
        all_goals (fin_cases v2 <;> fin_cases v3)
        all_goals try first
          | exact absurd h23 (by decide)
          | exact absurd hne02 (by decide)
          | exact absurd hne03 (by decide)
          | exact absurd hne12 (by decide)
          | exact absurd hne13 (by decide)
        · left; ext k; fin_cases k <;> simp [h0, h1, h2, h3]
        · right; right; left; ext k; fin_cases k <;> simp [h0, h1, h2, h3, pRic] <;> decide
        · right; right; right; left; ext k; fin_cases k <;> simp [h0, h1, h2, h3, pRic, sw23] <;> decide
        · right; right; right; right; left; ext k; fin_cases k <;> simp [h0, h1, h2, h3, pRic, sw01] <;> decide
        · right; right; right; right; right; ext k; fin_cases k <;> simp [h0, h1, h2, h3, pRic, sw01, sw23] <;> decide
        · right; left; ext k; fin_cases k <;> simp [h0, h1, h2, h3, pK] <;> decide
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hT_id
      · rw [hT_K]; split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
      · rw [hT_Ric]; split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
      · rw [hT_l23, hT_Ric]; split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
      · rw [hT_l01, hT_Ric]; split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
      · rw [hT_l01, hT_l23, hT_Ric]; split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
    by_cases h01 : σ 0 < σ 1 <;> by_cases h23 : σ 2 < σ 3
    · exact hnorm σ h01 h23
    · have h23' : (σ * sw23) 2 < (σ * sw23) 3 := by
        have hne : σ 2 ≠ σ 3 := fun h => by have := σ.injective h; omega
        simp only [sw23, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        omega
      have h01' : (σ * sw23) 0 < (σ * sw23) 1 := by
        simpa [sw23, Equiv.swap_apply_of_ne_of_ne] using h01
      rw [← hT_r23 σ, hnorm _ h01' h23']
      simp [sw23, Equiv.swap_apply_of_ne_of_ne]
    · have h01' : (σ * sw01) 0 < (σ * sw01) 1 := by
        have hne : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; omega
        simp only [sw01, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        omega
      have h23' : (σ * sw01) 2 < (σ * sw01) 3 := by
        simpa [sw01, Equiv.swap_apply_of_ne_of_ne] using h23
      rw [← hT_r01 σ, hnorm _ h01' h23']
      simp only [sw01, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, and_comm]
    · have h01' : (σ * sw01 * sw23) 0 < (σ * sw01 * sw23) 1 := by
        have hne : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; omega
        simp only [sw01, sw23, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
          Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
        omega
      have h23' : (σ * sw01 * sw23) 2 < (σ * sw01 * sw23) 3 := by
        have hne : σ 2 ≠ σ 3 := fun h => by have := σ.injective h; omega
        simp only [sw01, sw23, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
          Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
        omega
      rw [← hT_r01 σ, ← hT_r23 (σ * sw01), hnorm _ h01' h23']
      simp only [sw01, sw23, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3),
        and_comm]
  simp_rw [hT_val]
  rw [sum_perm_fin4_pair (fun p q => if p < 2 ∧ q < 2 then R2 else if 2 ≤ p ∧ 2 ≤ q then K else -Ric2)]
  have hsum16 : ∀ (x y z : ℝ),
      (1 / 4 : ℝ) * (2 * ∑ p : Fin 4, ∑ q : Fin 4,
        if p ≠ q then (if p < 2 ∧ q < 2 then x else if 2 ≤ p ∧ 2 ≤ q then y else -z) else 0) =
      y - 4 * z + x := by
    intro x y z
    simp only [Fin.sum_univ_four]
    norm_num
    ring
  exact hsum16 R2 K Ric2

private noncomputable def frameRiemann {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (x : Fin 4 → ℝ) (a b p q : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    e.frame x α a * e.frame x β b * e.frame x μ p * e.frame x ν q *
      g.riemannLower α β μ ν x

private theorem curvForm_eq_sum_frameRiemann {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (a b μ ν : Fin 4) :
    sigDiag 3 s b * e.curvForm a b μ ν x =
      ∑ p : Fin 4, ∑ q : Fin 4,
        (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
          e.coframe x p μ * e.coframe x q ν := by
  have hlow : sigDiag 3 s b * e.curvForm a b μ ν x =
      sigDiag 3 s a * sigDiag 3 s b * e.curvFormLower a b μ ν x := by
    unfold curvFormLower
    have hsq := sigDiag_mul_self e.hs a
    calc
      sigDiag 3 s b * e.curvForm a b μ ν x
        = (sigDiag 3 s a * sigDiag 3 s a) * (sigDiag 3 s b * e.curvForm a b μ ν x) := by
          rw [hsq, one_mul]
      _ = sigDiag 3 s a * sigDiag 3 s b * (sigDiag 3 s a * e.curvForm a b μ ν x) := by ring
  rw [hlow, e.curvFormLower_eq_riemannLower hx he a b μ ν]
  have hrecon :
      ∑ p : Fin 4, ∑ q : Fin 4, e.frameRiemann x a b p q * e.coframe x p μ * e.coframe x q ν =
      ∑ α : Fin 4, ∑ β : Fin 4, e.frame x α a * e.frame x β b * g.riemannLower α β μ ν x := by
    unfold frameRiemann
    simp_rw [Finset.sum_mul]
    calc
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          e.frame x α a * e.frame x β b * e.frame x γ p * e.frame x δ q *
            g.riemannLower α β γ δ x * e.coframe x p μ * e.coframe x q ν
        = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            e.frame x α a * e.frame x β b * g.riemannLower α β γ δ x *
              (∑ p : Fin 4, e.frame x γ p * e.coframe x p μ) *
              (∑ q : Fin 4, e.frame x δ q * e.coframe x q ν) := by
          have hswap_q : ∀ p : Fin 4,
              ∑ q : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                e.frame x α a * e.frame x β b * e.frame x γ p * e.frame x δ q *
                  g.riemannLower α β γ δ x * e.coframe x p μ * e.coframe x q ν =
              ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ q : Fin 4,
                e.frame x α a * e.frame x β b * e.frame x γ p * e.frame x δ q *
                  g.riemannLower α β γ δ x * e.coframe x p μ * e.coframe x q ν :=
            fun p => (sum_comm_4_1 _).symm
          simp_rw [hswap_q]
          rw [(sum_comm_4_1 _).symm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
          rw [show (e.frame x α a * e.frame x β b * g.riemannLower α β γ δ x) *
                (∑ p : Fin 4, e.frame x γ p * e.coframe x p μ) =
                ∑ p : Fin 4, (e.frame x α a * e.frame x β b * g.riemannLower α β γ δ x) *
                  (e.frame x γ p * e.coframe x p μ) from Finset.mul_sum ..,
              Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            e.frame x α a * e.frame x β b * g.riemannLower α β γ δ x *
              (if γ = μ then (1 : ℝ) else 0) * (if δ = ν then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by
              rw [e.sum_frame_mul_coframe hx γ μ, e.sum_frame_mul_coframe hx δ ν]
      _ = ∑ α : Fin 4, ∑ β : Fin 4, e.frame x α a * e.frame x β b * g.riemannLower α β μ ν x := by
          simp
  rw [← hrecon, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

private theorem frameRiemann_ricci {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (b d : Fin 4) :
    ∑ a : Fin 4, sigDiag 3 s a * e.frameRiemann x a b a d =
      ∑ σ : Fin 4, ∑ ν : Fin 4, e.frame x σ b * e.frame x ν d * g.ricci σ ν x := by
  unfold frameRiemann
  simp_rw [Finset.mul_sum]
  calc
    ∑ a : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        sigDiag 3 s a * (e.frame x α a * e.frame x β b * e.frame x μ a * e.frame x ν d *
          g.riemannLower α β μ ν x)
      = ∑ β : Fin 4, ∑ ν : Fin 4, e.frame x β b * e.frame x ν d *
          ∑ μ : Fin 4, ∑ α : Fin 4,
            (∑ a : Fin 4, sigDiag 3 s a * e.frame x μ a * e.frame x α a) *
              g.riemannLower α β μ ν x := by
        rw [(sum_comm_4_1 (fun α β μ ν a =>
          sigDiag 3 s a * (e.frame x α a * e.frame x β b * e.frame x μ a * e.frame x ν d *
            g.riemannLower α β μ ν x))).symm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        trans (∑ α : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ a : Fin 4,
          sigDiag 3 s a * (e.frame x α a * e.frame x β b * e.frame x μ a * e.frame x ν d *
            g.riemannLower α β μ ν x))
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ β : Fin 4, ∑ ν : Fin 4, e.frame x β b * e.frame x ν d *
          ∑ μ : Fin 4, ∑ α : Fin 4, g.inv x μ α * g.riemannLower α β μ ν x := by
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ => ?_
        refine congrArg ((e.frame x β b * e.frame x ν d) * ·) ?_
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => by
          rw [← e.inv_metric_eq hx μ α]
    _ = ∑ σ : Fin 4, ∑ ν : Fin 4, e.frame x σ b * e.frame x ν d * g.ricci σ ν x := by
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
        refine congrArg ((e.frame x σ b * e.frame x ν d) * ·) ?_
        unfold MetricField.ricci
        refine Finset.sum_congr rfl fun μ _ => g.sum_inv_mul_riemannLower hx μ σ μ ν

private theorem frameRiemann_kretschmann {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
        e.frameRiemann x a b c d * e.frameRiemann x a b c d = g.kretschmann x := by
  unfold MetricField.kretschmann MetricField.riemannUpper frameRiemann
  simp_rw [e.inv_metric_eq hx]
  symm
  calc
    ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (∑ α' : Fin 4, ∑ β' : Fin 4, ∑ μ' : Fin 4, ∑ ν' : Fin 4,
          (∑ a : Fin 4, sigDiag 3 s a * e.frame x α a * e.frame x α' a) *
          (∑ b : Fin 4, sigDiag 3 s b * e.frame x β b * e.frame x β' b) *
          (∑ c : Fin 4, sigDiag 3 s c * e.frame x μ c * e.frame x μ' c) *
          (∑ d : Fin 4, sigDiag 3 s d * e.frame x ν d * e.frame x ν' d) *
          g.riemannLower α' β' μ' ν' x) *
        g.riemannLower α β μ ν x
      = ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
              (e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                g.riemannLower α β μ ν x) *
              (∑ α' : Fin 4, ∑ β' : Fin 4, ∑ μ' : Fin 4, ∑ ν' : Fin 4,
                e.frame x α' a * e.frame x β' b * e.frame x μ' c * e.frame x ν' d *
                  g.riemannLower α' β' μ' ν' x) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        have hpull : ∀ α' β' μ' ν' : Fin 4,
            (∑ a : Fin 4, sigDiag 3 s a * e.frame x α a * e.frame x α' a) *
            (∑ b : Fin 4, sigDiag 3 s b * e.frame x β b * e.frame x β' b) *
            (∑ c : Fin 4, sigDiag 3 s c * e.frame x μ c * e.frame x μ' c) *
            (∑ d : Fin 4, sigDiag 3 s d * e.frame x ν d * e.frame x ν' d) *
            g.riemannLower α' β' μ' ν' x * g.riemannLower α β μ ν x =
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
                (e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                  g.riemannLower α β μ ν x) *
                (e.frame x α' a * e.frame x β' b * e.frame x μ' c * e.frame x ν' d *
                  g.riemannLower α' β' μ' ν' x) := by
          intro α' β' μ' ν'
          have h4 : ∀ (f1 f2 f3 f4 : Fin 4 → ℝ) (c : ℝ),
              (∑ a, f1 a) * (∑ b, f2 b) * (∑ p, f3 p) * (∑ q, f4 q) * c =
              ∑ a, ∑ b, ∑ p, ∑ q, f1 a * f2 b * f3 p * f4 q * c := by
            intro f1 f2 f3 f4 c
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [show f1 a * ∑ b, f2 b = ∑ b, f1 a * f2 b from Finset.mul_sum ..,
                Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [show f1 a * f2 b * ∑ p, f3 p = ∑ p, f1 a * f2 b * f3 p from Finset.mul_sum ..,
                Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [show f1 a * f2 b * f3 p * ∑ q, f4 q = ∑ q, f1 a * f2 b * f3 p * f4 q from Finset.mul_sum ..,
                Finset.sum_mul]
          rw [mul_assoc _ (g.riemannLower α' β' μ' ν' x) (g.riemannLower α β μ ν x), h4]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
        trans (∑ α' : Fin 4, ∑ β' : Fin 4, ∑ μ' : Fin 4, ∑ ν' : Fin 4,
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
                (e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                  g.riemannLower α β μ ν x) *
                (e.frame x α' a * e.frame x β' b * e.frame x μ' c * e.frame x ν' d *
                  g.riemannLower α' β' μ' ν' x))
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun β' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν' _ => hpull α' β' μ' ν'
        · rw [sum_comm_4_4 (fun α' β' μ' ν' a b c d =>
            sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
              (e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                g.riemannLower α β μ ν x) *
              (e.frame x α' a * e.frame x β' b * e.frame x μ' c * e.frame x ν' d *
                g.riemannLower α' β' μ' ν' x))]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ' _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
            (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                g.riemannLower α β μ ν x) *
            (∑ α' : Fin 4, ∑ β' : Fin 4, ∑ μ' : Fin 4, ∑ ν' : Fin 4,
              e.frame x α' a * e.frame x β' b * e.frame x μ' c * e.frame x ν' d *
                g.riemannLower α' β' μ' ν' x) := by
        rw [sum_comm_4_4 (fun α β μ ν a b c d =>
          sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
            (e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
              g.riemannLower α β μ ν x) *
            (∑ α' : Fin 4, ∑ β' : Fin 4, ∑ μ' : Fin 4, ∑ ν' : Fin 4,
              e.frame x α' a * e.frame x β' b * e.frame x μ' c * e.frame x ν' d *
                g.riemannLower α' β' μ' ν' x))]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [show sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
              (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
                e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                  g.riemannLower α β μ ν x) =
              ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
                sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
                  (e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                    g.riemannLower α β μ ν x) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_mul]

private theorem frameRiemann_ricciSq {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) :
    ∑ b : Fin 4, ∑ d : Fin 4, sigDiag 3 s b * sigDiag 3 s d *
        (∑ a : Fin 4, sigDiag 3 s a * e.frameRiemann x a b a d) *
        (∑ c : Fin 4, sigDiag 3 s c * e.frameRiemann x c b c d) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        g.inv x μ α * g.inv x ν β * g.ricci μ ν x * g.ricci α β x := by
  simp_rw [e.frameRiemann_ricci hx, e.inv_metric_eq hx]
  symm
  calc
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (∑ b : Fin 4, sigDiag 3 s b * e.frame x μ b * e.frame x α b) *
        (∑ d : Fin 4, sigDiag 3 s d * e.frame x ν d * e.frame x β d) *
        g.ricci μ ν x * g.ricci α β x
      = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          sigDiag 3 s b * sigDiag 3 s d *
            (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
            (∑ α : Fin 4, ∑ β : Fin 4, e.frame x α b * e.frame x β d * g.ricci α β x) := by
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        have hpull : ∀ α β : Fin 4,
            (∑ b : Fin 4, sigDiag 3 s b * e.frame x μ b * e.frame x α b) *
            (∑ d : Fin 4, sigDiag 3 s d * e.frame x ν d * e.frame x β d) *
            g.ricci μ ν x * g.ricci α β x =
            ∑ b : Fin 4, ∑ d : Fin 4,
              sigDiag 3 s b * sigDiag 3 s d *
                (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
                (e.frame x α b * e.frame x β d * g.ricci α β x) := by
          intro α β
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by ring
        simp_rw [hpull]
        rw [Finset.sum_comm]
        trans (∑ β, ∑ b, ∑ α, ∑ d, sigDiag 3 s b * sigDiag 3 s d *
            (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
            (e.frame x α b * e.frame x β d * g.ricci α β x))
        · refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          trans (∑ β, ∑ d, ∑ α, sigDiag 3 s b * sigDiag 3 s d *
              (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
              (e.frame x α b * e.frame x β d * g.ricci α β x))
          · refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum ..).symm
    _ = ∑ b : Fin 4, ∑ d : Fin 4, sigDiag 3 s b * sigDiag 3 s d *
          (∑ μ : Fin 4, ∑ ν : Fin 4, e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
          (∑ α : Fin 4, ∑ β : Fin 4, e.frame x α b * e.frame x β d * g.ricci α β x) := by
        rw [Finset.sum_comm]
        trans (∑ ν, ∑ b, ∑ μ, ∑ d, sigDiag 3 s b * sigDiag 3 s d *
            (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
            (∑ α, ∑ β, e.frame x α b * e.frame x β d * g.ricci α β x))
        · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          trans (∑ ν, ∑ d, ∑ μ, sigDiag 3 s b * sigDiag 3 s d *
              (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
              (∑ α, ∑ β, e.frame x α b * e.frame x β d * g.ricci α β x))
          · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            rw [show sigDiag 3 s b * sigDiag 3 s d *
                  (∑ μ : Fin 4, ∑ ν : Fin 4, e.frame x μ b * e.frame x ν d * g.ricci μ ν x) =
                  ∑ μ : Fin 4, ∑ ν : Fin 4,
                    sigDiag 3 s b * sigDiag 3 s d *
                      (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => Finset.mul_sum ..]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => (Finset.sum_mul ..).symm

private theorem frameRiemann_scalar {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) :
    ∑ a : Fin 4, ∑ b : Fin 4, sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b a b =
      g.scalarCurvature x := by
  calc
    ∑ a : Fin 4, ∑ b : Fin 4, sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b a b
      = ∑ b : Fin 4, sigDiag 3 s b * ∑ a : Fin 4, sigDiag 3 s a * e.frameRiemann x a b a b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ b : Fin 4, sigDiag 3 s b *
          ∑ σ : Fin 4, ∑ ν : Fin 4, e.frame x σ b * e.frame x ν b * g.ricci σ ν x := by
        refine Finset.sum_congr rfl fun b _ => by rw [e.frameRiemann_ricci hx b b]
    _ = ∑ σ : Fin 4, ∑ ν : Fin 4, g.inv x σ ν * g.ricci σ ν x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [e.inv_metric_eq hx σ ν, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ = g.scalarCurvature x := rfl

/-- **Theorem 1 (4D Pfaffian–Gauss–Bonnet identity)**: for a `C^2` orthonormal coframe `e`
of a 4D metric `g` of signature `(s, +, +, +)` (`s^2 = 1`), the Cartan curvature Pfaffian
density equals `det(e) * 𝒢`:
`e.pfaffianDensity x = (e.coframe x).det * g.gaussBonnetDensity x`. -/
theorem pfaffianDensity_eq_det_mul_gaussBonnet {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2) :
    e.pfaffianDensity x = (e.coframe x).det * g.gaussBonnetDensity x := by
  have hg2 : g.IsSmooth 2 := e.metric_isSmooth he
  have hpf :
      e.pfaffianDensity x =
        (e.coframe x).det *
          ((1 / 4 : ℝ) *
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
                leviCivita4 a b c d * leviCivita4 p q r t *
                  (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
                  (sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t)) := by
    unfold pfaffianDensity
    have hinner : ∀ a b c d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            (sigDiag 3 s b * e.curvForm a b μ ν x) *
            (sigDiag 3 s d * e.curvForm c d ρ σ x) =
        (e.coframe x).det *
          ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
            leviCivita4 a b c d * leviCivita4 p q r t *
              (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
              (sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t) := by
      intro a b c d
      simp_rw [e.curvForm_eq_sum_frameRiemann hx he]
      have hexp : ∀ μ ν ρ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            (∑ p : Fin 4, ∑ q : Fin 4,
              sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q * e.coframe x p μ * e.coframe x q ν) *
            (∑ r : Fin 4, ∑ t : Fin 4,
              sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t * e.coframe x r ρ * e.coframe x t σ) =
          ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
            (leviCivita4 a b c d *
              (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
              (sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t)) *
            (leviCivita4 μ ν ρ σ * e.coframe x p μ * e.coframe x q ν *
              e.coframe x r ρ * e.coframe x t σ) := by
        intro μ ν ρ σ
        rw [show (leviCivita4 a b c d * leviCivita4 μ ν ρ σ) *
              (∑ p : Fin 4, ∑ q : Fin 4,
                sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q * e.coframe x p μ * e.coframe x q ν) =
              ∑ p : Fin 4, (leviCivita4 a b c d * leviCivita4 μ ν ρ σ) *
                (∑ q : Fin 4, sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q *
                  e.coframe x p μ * e.coframe x q ν) from Finset.mul_sum ..,
            Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [show (leviCivita4 a b c d * leviCivita4 μ ν ρ σ) *
              (∑ q : Fin 4, sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q *
                e.coframe x p μ * e.coframe x q ν) =
              ∑ q : Fin 4, (leviCivita4 a b c d * leviCivita4 μ ν ρ σ) *
                (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q *
                  e.coframe x p μ * e.coframe x q ν) from Finset.mul_sum ..,
            Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      simp_rw [hexp]
      rw [sum_comm_4_4 (fun μ ν ρ σ p q r t =>
        (leviCivita4 a b c d *
          (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
          (sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t)) *
        (leviCivita4 μ ν ρ σ * e.coframe x p μ * e.coframe x q ν *
          e.coframe x r ρ * e.coframe x t σ))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hfactor :
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (leviCivita4 a b c d *
              (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
              (sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t)) *
            (leviCivita4 μ ν ρ σ * e.coframe x p μ * e.coframe x q ν *
              e.coframe x r ρ * e.coframe x t σ) =
          (leviCivita4 a b c d *
            (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
            (sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t)) *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν ρ σ * e.coframe x p μ * e.coframe x q ν *
              e.coframe x r ρ * e.coframe x t σ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]
      rw [hfactor, sum_leviCivita4_matrix_mul]
      ring
    simp_rw [hinner]
    rw [← mul_assoc, mul_comm (e.coframe x).det (1 / 4 : ℝ), mul_assoc]
    refine congrArg ((1 / 4 : ℝ) * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
  rw [hpf]
  refine congrArg ((e.coframe x).det * ·) ?_
  have hRf1 : ∀ a b p q, e.frameRiemann x a b p q = -e.frameRiemann x b a p q := by
    intro a b p q
    unfold frameRiemann
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [g.riemannLower_antisymm_first hx hg2 β α μ ν]; ring
  have hRf2 : ∀ a b p q, e.frameRiemann x a b p q = -e.frameRiemann x a b q p := by
    intro a b p q
    unfold frameRiemann
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [g.riemannLower_antisymm_last α β ν μ x]; ring
  have hRf3 : ∀ a b p q, e.frameRiemann x a b p q = e.frameRiemann x p q a b := by
    intro a b p q
    unfold frameRiemann
    have hcomm : ∀ F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
        (∑ α, ∑ β, ∑ μ, ∑ ν, F α β μ ν) = (∑ μ, ∑ ν, ∑ α, ∑ β, F α β μ ν) := by
      intro F
      rw [Finset.sum_comm]
      trans (∑ β, ∑ μ, ∑ α, ∑ ν, F α β μ ν)
      · refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        trans (∑ β, ∑ ν, ∑ α, F α β μ ν)
        · refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [g.riemannLower_pair_symm hx hg2 α β μ ν]; ring
  rw [pfaffian_frame_algebra (sigDiag 3 s) (e.frameRiemann x) hRf1 hRf2 hRf3]
  unfold MetricField.gaussBonnetDensity
  rw [e.frameRiemann_kretschmann hx, e.frameRiemann_ricciSq hx, e.frameRiemann_scalar hx]

/-- Corollary of Theorem 1 for an oriented orthonormal coframe (`0 < det e`):
`e.pfaffianDensity x = g.volDensity x * g.gaussBonnetDensity x`. -/
theorem pfaffianDensity_eq_volDensity_mul_gaussBonnet {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (hpos : 0 < (e.coframe x).det) :
    e.pfaffianDensity x = g.volDensity x * g.gaussBonnetDensity x := by
  rw [e.pfaffianDensity_eq_det_mul_gaussBonnet hx he, e.det_eq_volDensity hx hpos]

/-! ### 4. Chern transgression 3-form and Theorem 2 (`sum_partialDeriv_chernTransgression`) -/

/-- Raised spin connection 1-form `ω^{ab}_μ = η_b ω^a_{bμ}`. -/
private noncomputable def connUp {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (a b μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  sigDiag 3 s b * e.connForm a b μ x

private theorem connUp_antisymm {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 1)
    (a b μ : Fin 4) :
    e.connUp a b μ x = -e.connUp b a μ x := by
  unfold connUp
  have hc := e.connForm_metric_compat hx he a b μ
  have hmul : sigDiag 3 s a * sigDiag 3 s b *
      (sigDiag 3 s a * e.connForm a b μ x + sigDiag 3 s b * e.connForm b a μ x) = 0 := by
    rw [hc, mul_zero]
  have ha := sigDiag_mul_self e.hs a
  have hb := sigDiag_mul_self e.hs b
  have hsum : sigDiag 3 s b * e.connForm a b μ x + sigDiag 3 s a * e.connForm b a μ x = 0 := by
    linear_combination hmul - (sigDiag 3 s b * e.connForm a b μ x) * ha -
      (sigDiag 3 s a * e.connForm b a μ x) * hb
  linarith

private theorem connUp_self {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 1)
    (a μ : Fin 4) :
    e.connUp a a μ x = 0 := by
  have h := e.connUp_antisymm hx he a a μ
  linarith

private theorem contDiffOn_connUp {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {k : WithTop ℕ∞} (he : e.IsSmooth (k + 1))
    (a b μ : Fin 4) :
    ContDiffOn ℝ k (e.connUp a b μ) g.domain :=
  contDiffOn_const.mul (e.contDiffOn_connForm he a b μ)

private theorem differentiableAt_connUp {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (a b μ : Fin 4) :
    DifferentiableAt ℝ (e.connUp a b μ) x :=
  (e.differentiableAt_connForm hx he a b μ).const_mul _

private theorem partialDeriv_connUp_antisymm {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 1)
    (ρ a b μ : Fin 4) :
    partialDeriv ρ (e.connUp a b μ) x = -partialDeriv ρ (e.connUp b a μ) x := by
  rw [partialDeriv_congr_on ρ g.isOpen_domain hx (fun _ hy => e.connUp_antisymm hy he a b μ),
      partialDeriv_neg]

private theorem curvUp_eq {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (a b μ ν : Fin 4) :
    sigDiag 3 s b * e.curvForm a b μ ν x =
      partialDeriv μ (e.connUp a b ν) x - partialDeriv ν (e.connUp a b μ) x +
      ∑ f : Fin 4, sigDiag 3 s f *
        (e.connUp a f μ x * e.connUp f b ν x - e.connUp a f ν x * e.connUp f b μ x) := by
  unfold curvForm connUp
  rw [partialDeriv_const_mul μ _ (e.differentiableAt_connForm hx he a b ν),
      partialDeriv_const_mul ν _ (e.differentiableAt_connForm hx he a b μ),
      mul_add, mul_sub, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun f _ => ?_)
  have hf := sigDiag_mul_self e.hs f
  linear_combination
    (sigDiag 3 s b * (e.connForm a f μ x * e.connForm f b ν x -
      e.connForm a f ν x * e.connForm f b μ x)) * hf.symm

/-- The 4D Chern transgression 3-form represented as a contravariant 4-vector density `J^μ(x)`:
`J^μ = (1 / 2) ∑ ε_{abcd} ε_{μνρσ} ω^{ab}_ν Ω^{cd}_{ρσ}
       - (1 / 3) ∑ ε_{abcd} ε_{μνρσ} η_f ω^{ab}_ν ω^{cf}_ρ ω^{fd}_σ`. -/
noncomputable def chernTransgression {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
          (sigDiag 3 s b * e.connForm a b ν x) *
          (sigDiag 3 s d * e.curvForm c d ρ σ x) -
  (1 / 3 : ℝ) *
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
          (sigDiag 3 s b * e.connForm a b ν x) *
          (sigDiag 3 s f * e.connForm c f ρ x) *
          (sigDiag 3 s d * e.connForm f d σ x)

private noncomputable def chernJ1 {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
        e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x

private noncomputable def chernJ2 {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
      leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
        e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x

/-- Helper: antisymmetrizing a `(ρ, σ)`-dependent term against `leviCivita4 μ ν ρ σ` doubles it. -/
private theorem sum_leviCivita4_sub_swap23 (μ ν : Fin 4) (F : Fin 4 → Fin 4 → ℝ) :
    ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * (F ρ σ - F σ ρ) =
      2 * ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * F ρ σ := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hswap : ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * F σ ρ =
      - ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * F ρ σ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [leviCivita4_swap23 μ ν σ ρ]; ring
  rw [hswap]; ring

/-- Helper: antisymmetrizing a `(μ, ν)`-dependent term against `leviCivita4 μ ν ρ σ` doubles it. -/
private theorem sum_leviCivita4_sub_swap01 (ρ σ : Fin 4) (F : Fin 4 → Fin 4 → ℝ) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν ρ σ * (F μ ν - F ν μ) =
      2 * ∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν ρ σ * F μ ν := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hswap : ∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν ρ σ * F ν μ =
      - ∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν ρ σ * F μ ν := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [leviCivita4_swap01 ν μ ρ σ]; ring
  rw [hswap]; ring

private theorem chernTransgression_eq_J1_add_J2 {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (μ : Fin 4) :
    e.chernTransgression x μ = e.chernJ1 x μ + (2 / 3 : ℝ) * e.chernJ2 x μ := by
  unfold chernTransgression chernJ1 chernJ2
  have hinner : ∀ a b c d ν : Fin 4,
      ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
          (sigDiag 3 s b * e.connForm a b ν x) *
          (sigDiag 3 s d * e.curvForm c d ρ σ x) =
      2 * (∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
              e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x) +
      2 * (∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
              e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x) := by
    intro a b c d ν
    let K : ℝ := leviCivita4 a b c d * e.connUp a b ν x
    let B : Fin 4 → Fin 4 → ℝ := fun ρ σ =>
      partialDeriv ρ (e.connUp c d σ) x +
        ∑ f : Fin 4, sigDiag 3 s f * e.connUp c f ρ x * e.connUp f d σ x
    have hre : ∀ ρ σ : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
          (sigDiag 3 s b * e.connForm a b ν x) *
          (sigDiag 3 s d * e.curvForm c d ρ σ x) =
        K * (leviCivita4 μ ν ρ σ * (B ρ σ - B σ ρ)) := by
      intro ρ σ
      rw [e.curvUp_eq hx he c d ρ σ]
      dsimp only [K, B, connUp]
      have hsub : ∑ f : Fin 4, sigDiag 3 s f *
          (sigDiag 3 s f * e.connForm c f ρ x * (sigDiag 3 s d * e.connForm f d σ x) -
           sigDiag 3 s f * e.connForm c f σ x * (sigDiag 3 s d * e.connForm f d ρ x)) =
          (∑ f : Fin 4, sigDiag 3 s f * (sigDiag 3 s f * e.connForm c f ρ x) *
            (sigDiag 3 s d * e.connForm f d σ x)) -
          (∑ f : Fin 4, sigDiag 3 s f * (sigDiag 3 s f * e.connForm c f σ x) *
            (sigDiag 3 s d * e.connForm f d ρ x)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun f _ => by ring
      rw [hsub]; ring
    simp_rw [hre]
    have hpullK : (∑ ρ : Fin 4, ∑ σ : Fin 4, K * (leviCivita4 μ ν ρ σ * (B ρ σ - B σ ρ))) =
        K * ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * (B ρ σ - B σ ρ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => (Finset.mul_sum ..).symm
    rw [hpullK, sum_leviCivita4_sub_swap23 μ ν B]
    have hB : ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * B ρ σ =
        (∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * partialDeriv ρ (e.connUp c d σ) x) +
        (∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 μ ν ρ σ * (sigDiag 3 s f * e.connUp c f ρ x * e.connUp f d σ x)) := by
      dsimp only [B]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hB]
    have h1 : K * ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * partialDeriv ρ (e.connUp c d σ) x =
        ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by dsimp only [K]; ring
    have h2 : K * ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 μ ν ρ σ * (sigDiag 3 s f * e.connUp c f ρ x * e.connUp f d σ x) =
        ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by dsimp only [K]; ring
    rw [mul_left_comm K 2, mul_add, h1, h2, mul_add]
  have hfirst :
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            (sigDiag 3 s b * e.connForm a b ν x) *
            (sigDiag 3 s d * e.curvForm c d ρ σ x) =
      2 * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
                e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x) +
      2 * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
                e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x) := by
    simp_rw [hinner, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum ..).symm
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum ..).symm
  rw [hfirst]
  have hsecond :
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            (sigDiag 3 s b * e.connForm a b ν x) *
            (sigDiag 3 s f * e.connForm c f ρ x) *
            (sigDiag 3 s d * e.connForm f d σ x) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x := rfl
  rw [hsecond]
  ring

/-- Smoothness of the Chern transgression 4-vector density: when `e` is `C^3`,
`e.chernTransgression · μ` is `C^1` on `g.domain`. -/
theorem contDiffOn_chernTransgression {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (he : e.IsSmooth 3) (μ : Fin 4) :
    ContDiffOn ℝ 1 (fun y => e.chernTransgression y μ) g.domain := by
  have he2 : e.IsSmooth 2 := he.of_le (by norm_num)
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have hconn2 : ∀ a b ν : Fin 4, ContDiffOn ℝ 2 (e.connUp a b ν) g.domain :=
    fun a b ν => e.contDiffOn_connUp (k := 2) (h21.symm ▸ he) a b ν
  have hconn1 : ∀ a b ν : Fin 4, ContDiffOn ℝ 1 (e.connUp a b ν) g.domain :=
    fun a b ν => (hconn2 a b ν).of_le (by norm_num)
  have hJ1 : ContDiffOn ℝ 1 (fun y => e.chernJ1 y μ) g.domain := by
    unfold chernJ1
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ContDiffOn.sum fun c _ =>
      ContDiffOn.sum fun d _ => ContDiffOn.sum fun ν _ => ContDiffOn.sum fun ρ _ =>
        ContDiffOn.sum fun σ _ => ?_
    exact (contDiffOn_const.mul (hconn1 a b ν)).mul
      (contDiffOn_partialDeriv ρ g.isOpen_domain (hconn2 c d σ))
  have hJ2 : ContDiffOn ℝ 1 (fun y => e.chernJ2 y μ) g.domain := by
    unfold chernJ2
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ContDiffOn.sum fun c _ =>
      ContDiffOn.sum fun d _ => ContDiffOn.sum fun ν _ => ContDiffOn.sum fun ρ _ =>
        ContDiffOn.sum fun σ _ => ContDiffOn.sum fun f _ => ?_
    exact ((contDiffOn_const.mul (hconn1 a b ν)).mul (hconn1 c f ρ)).mul (hconn1 f d σ)
  exact (hJ1.add (contDiffOn_const.mul hJ2)).congr fun y hy =>
    e.chernTransgression_eq_J1_add_J2 hy he2 μ

/-- Pure 4D algebraic vanishing of the quartic `ω⁴` term in the Pfaffian expansion:
for any `W_{abμ} = -W_{baμ}`, `∑ ε_{abcd} ε_{μνρσ} η_f η_g W_{afμ} W_{fbν} W_{cgρ} W_{gdσ} = 0`. -/
private theorem quartic_connUp_vanishes (η : Fin 4 → ℝ) (W : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hanti : ∀ a b μ, W a b μ = -W b a μ) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        ∑ f : Fin 4, ∑ g : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * η g *
            W a f μ * W f b ν * W c g ρ * W g d σ = 0 := by
  have hself : ∀ a μ, W a a μ = 0 := fun a μ => by have := hanti a a μ; linarith
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  by_cases hbij : Function.Bijective ![a, b, c, d]
  · -- Pull `f, g` outside `μ, ν, ρ, σ`
    have hswap : ∀ f g : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 μ ν ρ σ * (W a f μ * W f b ν * W c g ρ * W g d σ) = 0 := by
      intro f g
      by_cases hfa : f = a
      · subst hfa; simp [hself]
      by_cases hfb : f = b
      · subst hfb; simp [hself]
      by_cases hgc : g = c
      · subst hgc; simp [hself]
      by_cases hgd : g = d
      · subst hgd; simp [hself]
      -- Since `![a,b,c,d]` is surjective, `f ∈ {c, d}` and `g ∈ {a, b}`
      have hf_cd : f = c ∨ f = d := by
        rcases hbij.2 f with ⟨i, hi⟩
        fin_cases i
        · exact absurd hi.symm hfa
        · exact absurd hi.symm hfb
        · exact Or.inl hi.symm
        · exact Or.inr hi.symm
      have hg_ab : g = a ∨ g = b := by
        rcases hbij.2 g with ⟨i, hi⟩
        fin_cases i
        · exact Or.inl hi.symm
        · exact Or.inr hi.symm
        · exact absurd hi.symm hgc
        · exact absurd hi.symm hgd
      rcases hf_cd with rfl | rfl <;> rcases hg_ab with rfl | rfl
      · -- `f = c, g = a` (here `a` is `g` and `c` is `f`): swap `μ ↔ ρ`
        have hneg :
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W f g ρ * W g d σ) =
            - ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W f g ρ * W g d σ) := by
          trans (∑ ν : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W f g ρ * W g d σ))
          · exact Finset.sum_comm
          trans (∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W f g ρ * W g d σ))
          · exact Finset.sum_congr rfl fun ν _ => Finset.sum_comm
          trans (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W f g ρ * W g d σ))
          · exact Finset.sum_comm
          trans (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
              -(leviCivita4 ρ ν μ σ * (W g f ρ * W f b ν * W f g μ * W g d σ)))
          · refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ =>
              Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
            rw [leviCivita4_swap02 ρ ν μ σ, hanti g f μ, hanti f g ρ]; ring
          · simp only [Finset.sum_neg_distrib]
        linarith
      · -- `f = c, g = b` (here `b` is `g` and `c` is `f`): swap `ν ↔ ρ`
        have hneg :
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W f g ρ * W g d σ) =
            - ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W f g ρ * W g d σ) := by
          trans (∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              -(leviCivita4 μ ρ ν σ * (W a f μ * W f g ρ * W f g ν * W g d σ)))
          · refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ =>
              Finset.sum_congr rfl fun σ _ => ?_
            rw [leviCivita4_swap12 μ ρ ν σ]; ring
          · simp only [Finset.sum_neg_distrib]
        linarith
      · -- `f = d, g = a` (here `a` is `g` and `d` is `f`): swap `μ ↔ σ`
        have hneg :
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W c g ρ * W g f σ) =
            - ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W c g ρ * W g f σ) := by
          have hsw03 : ∀ x y z w : Fin 4, leviCivita4 w y z x = -leviCivita4 x y z w := by
            intro x y z w
            rw [leviCivita4_swap02 z y w x, leviCivita4_swap23 z y x w, leviCivita4_swap02 x y z w]
            ring
          have hcomm03 : ∀ F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
              (∑ μ, ∑ ν, ∑ ρ, ∑ σ, F μ ν ρ σ) = (∑ σ, ∑ ν, ∑ ρ, ∑ μ, F μ ν ρ σ) := by
            intro F
            rw [Finset.sum_comm]
            trans (∑ ν, ∑ ρ, ∑ μ, ∑ σ, F μ ν ρ σ)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            trans (∑ ν, ∑ ρ, ∑ σ, ∑ μ, F μ ν ρ σ)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            trans (∑ ν, ∑ σ, ∑ ρ, ∑ μ, F μ ν ρ σ)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            exact Finset.sum_comm
          refine Eq.trans (hcomm03 (fun μ ν ρ σ =>
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W c g ρ * W g f σ))) ?_
          trans (∑ σ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4,
              -(leviCivita4 σ ν ρ μ * (W g f σ * W f b ν * W c g ρ * W g f μ)))
          · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ =>
              Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ => ?_
            rw [hsw03 σ ν ρ μ]; ring
          · simp only [Finset.sum_neg_distrib]
        linarith
      · -- `f = d, g = b` (here `b` is `g` and `d` is `f`): swap `ν ↔ σ`
        have hneg :
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W c g ρ * W g f σ) =
            - ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W c g ρ * W g f σ) := by
          have hsw13 : ∀ x y z w : Fin 4, leviCivita4 x w z y = -leviCivita4 x y z w := by
            intro x y z w
            rw [leviCivita4_swap12 x z w y, leviCivita4_swap23 x z y w, leviCivita4_swap12 x y z w]
            ring
          trans (∑ μ : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
              leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W c g ρ * W g f σ))
          · refine Finset.sum_congr rfl fun μ _ => ?_
            trans (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
                leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W c g ρ * W g f σ))
            · exact Finset.sum_comm
            trans (∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
                leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W c g ρ * W g f σ))
            · exact Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
            exact Finset.sum_comm
          trans (∑ μ : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
              -(leviCivita4 μ σ ρ ν * (W a f μ * W f g σ * W c g ρ * W g f ν)))
          · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ =>
              Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ => ?_
            rw [hsw13 μ σ ρ ν, hanti f g ν, hanti g f σ]; ring
          · simp only [Finset.sum_neg_distrib]
        linarith
    -- Commute `f, g` outside `μ, ν, ρ, σ` and apply `hswap`
    have hcomm :
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4, ∑ g : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * η g *
            W a f μ * W f b ν * W c g ρ * W g d σ =
        ∑ f : Fin 4, ∑ g : Fin 4, (leviCivita4 a b c d * η f * η g) *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν ρ σ * (W a f μ * W f b ν * W c g ρ * W g d σ) := by
      have h1 : ∀ f : Fin 4,
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ g : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * η g *
              W a f μ * W f b ν * W c g ρ * W g d σ) =
          ∑ g : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * η g *
              W a f μ * W f b ν * W c g ρ * W g d σ :=
        fun f => sum_comm_4_1 _
      rw [sum_comm_4_1 (fun μ ν ρ σ f => ∑ g : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * η g *
          W a f μ * W f b ν * W c g ρ * W g d σ)]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [h1 f]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hcomm]
    exact Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => by rw [hswap f g, mul_zero]
  · have h0 : leviCivita4 a b c d = 0 := by unfold leviCivita4; rw [dite_eq_right hbij]
    simp [h0]

private theorem sum_comm_2_2 {α : Type*} [Fintype α] (F : α → α → α → α → ℝ) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, F a b c d) =
    (∑ c : α, ∑ d : α, ∑ a : α, ∑ b : α, F a b c d) := by
  rw [Finset.sum_comm]
  trans (∑ b : α, ∑ c : α, ∑ a : α, ∑ d : α, F a b c d)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  trans (∑ b : α, ∑ d : α, ∑ a : α, F a b c d)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Expansion of `e.pfaffianDensity x` into `∂ω · ∂ω` and `2 ∂ω · ω · ω` terms (the `ω⁴` term
vanishes identically in 4D). -/
private theorem pfaffianDensity_eq_domega_plus_cubic {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2) :
    e.pfaffianDensity x =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            partialDeriv μ (e.connUp a b ν) x * partialDeriv ρ (e.connUp c d σ) x) +
      2 * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x) := by
  have he1 : e.IsSmooth 1 := he.of_le (by norm_num)
  let A : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b μ ν =>
    partialDeriv μ (e.connUp a b ν) x +
      ∑ f : Fin 4, sigDiag 3 s f * e.connUp a f μ x * e.connUp f b ν x
  have hcurvA : ∀ a b μ ν : Fin 4,
      sigDiag 3 s b * e.curvForm a b μ ν x = A a b μ ν - A a b ν μ := by
    intro a b μ ν
    rw [e.curvUp_eq hx he a b μ ν]
    dsimp only [A]
    have hsub : ∑ f : Fin 4, sigDiag 3 s f *
        (e.connUp a f μ x * e.connUp f b ν x - e.connUp a f ν x * e.connUp f b μ x) =
        (∑ f : Fin 4, sigDiag 3 s f * e.connUp a f μ x * e.connUp f b ν x) -
        (∑ f : Fin 4, sigDiag 3 s f * e.connUp a f ν x * e.connUp f b μ x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => by ring
    rw [hsub]; ring
  have hpfA :
      e.pfaffianDensity x =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ := by
    unfold pfaffianDensity
    have hinner : ∀ a b c d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            (sigDiag 3 s b * e.curvForm a b μ ν x) *
            (sigDiag 3 s d * e.curvForm c d ρ σ x) =
        4 * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ := by
      intro a b c d
      simp_rw [hcurvA]
      have h1 : ∀ μ ν : Fin 4,
          ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * (A c d ρ σ - A c d σ ρ) =
          2 * ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * A c d ρ σ := by
        intro μ ν
        have hl : ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * (A c d ρ σ - A c d σ ρ) =
            (leviCivita4 a b c d * (A a b μ ν - A a b ν μ)) *
              ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * (A c d ρ σ - A c d σ ρ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
        rw [hl, sum_leviCivita4_sub_swap23 μ ν (A c d)]
        rw [show (leviCivita4 a b c d * (A a b μ ν - A a b ν μ)) *
              (2 * ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * A c d ρ σ) =
            2 * ((leviCivita4 a b c d * (A a b μ ν - A a b ν μ)) *
              ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * A c d ρ σ) by ring]
        refine congrArg (2 * ·) ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
      have h2 : ∀ ρ σ : Fin 4,
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * A c d ρ σ =
          2 * ∑ μ : Fin 4, ∑ ν : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ := by
        intro ρ σ
        have hl : ∑ μ : Fin 4, ∑ ν : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * A c d ρ σ =
            (leviCivita4 a b c d * A c d ρ σ) *
              ∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by ring
        rw [hl, sum_leviCivita4_sub_swap01 ρ σ (A a b)]
        rw [← mul_assoc, mul_comm (leviCivita4 a b c d * A c d ρ σ) 2, mul_assoc]
        refine congrArg (2 * ·) ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by ring
      calc
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * (A c d ρ σ - A c d σ ρ)
          = ∑ μ : Fin 4, ∑ ν : Fin 4, 2 * ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * A c d ρ σ :=
            Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => h1 μ ν
        _ = 2 * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * A c d ρ σ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum ..).symm
        _ = 2 * ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * A c d ρ σ := by
            rw [sum_comm_2_2]
        _ = 2 * ∑ ρ : Fin 4, ∑ σ : Fin 4, 2 * ∑ μ : Fin 4, ∑ ν : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ := by
            refine congrArg (2 * ·) (Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => h2 ρ σ)
        _ = 4 * ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
            refine congrArg (2 * ·) ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => (Finset.mul_sum ..).symm
        _ = 4 * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ := by
            rw [sum_comm_2_2]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [hinner a b c d]; ring
  rw [hpfA]
  have hsplit : ∀ a b c d μ ν ρ σ : Fin 4,
      leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ =
      (leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
        partialDeriv μ (e.connUp a b ν) x * partialDeriv ρ (e.connUp c d σ) x) +
      (∑ f : Fin 4, leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
        partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x) +
      (∑ f : Fin 4, leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
        e.connUp a f μ x * e.connUp f b ν x * partialDeriv ρ (e.connUp c d σ) x) +
      (∑ f : Fin 4, ∑ g : Fin 4, leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
        sigDiag 3 s f * sigDiag 3 s g *
        e.connUp a f μ x * e.connUp f b ν x * e.connUp c g ρ x * e.connUp g d σ x) := by
    intro a b c d μ ν ρ σ
    dsimp only [A]
    let C : ℝ := leviCivita4 a b c d * leviCivita4 μ ν ρ σ
    let D1 : ℝ := partialDeriv μ (e.connUp a b ν) x
    let D2 : ℝ := partialDeriv ρ (e.connUp c d σ) x
    let Q1 : ℝ := ∑ f : Fin 4, sigDiag 3 s f * e.connUp a f μ x * e.connUp f b ν x
    let Q2 : ℝ := ∑ g : Fin 4, sigDiag 3 s g * e.connUp c g ρ x * e.connUp g d σ x
    have hmul : C * (D1 + Q1) * (D2 + Q2) = C * D1 * D2 + C * D1 * Q2 + C * Q1 * D2 + C * Q1 * Q2 := by ring
    change C * (D1 + Q1) * (D2 + Q2) = _
    rw [hmul]
    have ht2 : C * D1 * Q2 = ∑ f : Fin 4, C * sigDiag 3 s f * D1 * e.connUp c f ρ x * e.connUp f d σ x := by
      dsimp only [Q2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
    have ht3 : C * Q1 * D2 = ∑ f : Fin 4, C * sigDiag 3 s f * e.connUp a f μ x * e.connUp f b ν x * D2 := by
      dsimp only [Q1]; rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun f _ => by ring
    have ht4 : C * Q1 * Q2 = ∑ f : Fin 4, ∑ g : Fin 4,
        C * sigDiag 3 s f * sigDiag 3 s g *
          e.connUp a f μ x * e.connUp f b ν x * e.connUp c g ρ x * e.connUp g d σ x := by
      dsimp only [Q1, Q2]
      rw [show C * (∑ f : Fin 4, sigDiag 3 s f * e.connUp a f μ x * e.connUp f b ν x) =
            ∑ f : Fin 4, C * (sigDiag 3 s f * e.connUp a f μ x * e.connUp f b ν x) from Finset.mul_sum ..,
          Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [ht2, ht3, ht4]
  have hsplit8 :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            partialDeriv μ (e.connUp a b ν) x * partialDeriv ρ (e.connUp c d σ) x) +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x) +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            e.connUp a f μ x * e.connUp f b ν x * partialDeriv ρ (e.connUp c d σ) x) +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4, ∑ g : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            sigDiag 3 s f * sigDiag 3 s g *
            e.connUp a f μ x * e.connUp f b ν x * e.connUp c g ρ x * e.connUp g d σ x) := by
    have hcongr := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun c _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun d _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun μ _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun ν _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun ρ _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun σ _ => hsplit a b c d μ ν ρ σ
    have hsum8_add : ∀ (F G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ μ, ∑ ν, ∑ ρ, ∑ σ, (F a b c d μ ν ρ σ + G a b c d μ ν ρ σ)) =
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ μ, ∑ ν, ∑ ρ, ∑ σ, F a b c d μ ν ρ σ) +
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ μ, ∑ ν, ∑ ρ, ∑ σ, G a b c d μ ν ρ σ) := by
      intro F G
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_add_distrib]
    rw [hcongr, hsum8_add, hsum8_add, hsum8_add]
  rw [hsplit8]
  have hcross :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            e.connUp a f μ x * e.connUp f b ν x * partialDeriv ρ (e.connUp c d σ) x) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x) := by
    rw [sum_comm_2_2 (fun a b c d => ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
      leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
        e.connUp a f μ x * e.connUp f b ν x * partialDeriv ρ (e.connUp c d σ) x)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [sum_comm_2_2 (fun μ ν ρ σ => ∑ f : Fin 4,
      leviCivita4 c d a b * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
        e.connUp c f μ x * e.connUp f d ν x * partialDeriv ρ (e.connUp a b σ) x)]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun f _ => ?_
    rw [leviCivita4_swap_pairs a b c d, leviCivita4_swap_pairs μ ν ρ σ]
    ring
  have hquart := quartic_connUp_vanishes (sigDiag 3 s) (fun a b μ => e.connUp a b μ x)
    (fun a b μ => e.connUp_antisymm hx he1 a b μ)
  rw [hcross, hquart]
  ring

/-- Divergence of `chernJ1`: the second-derivative terms cancel by Schwarz symmetry (`partialDeriv_comm`)
and antisymmetry of `leviCivita4`. -/
private theorem sum_partialDeriv_J1 {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 3) :
    ∑ μ : Fin 4, partialDeriv μ (fun y => e.chernJ1 y μ) x =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            partialDeriv μ (e.connUp a b ν) x * partialDeriv ρ (e.connUp c d σ) x := by
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have hconn2 : ∀ a b ν : Fin 4, ContDiffOn ℝ 2 (e.connUp a b ν) g.domain :=
    fun a b ν => e.contDiffOn_connUp (k := 2) (h21.symm ▸ he) a b ν
  have hd1 : ∀ a b ν : Fin 4, DifferentiableAt ℝ (e.connUp a b ν) x :=
    fun a b ν => differentiableAt_of_contDiffOn g.isOpen_domain hx (by norm_num) (hconn2 a b ν)
  have hd2 : ∀ ρ c d σ : Fin 4, DifferentiableAt ℝ (partialDeriv ρ (e.connUp c d σ)) x :=
    fun ρ c d σ => differentiableAt_partialDeriv ρ g.isOpen_domain hx le_rfl (hconn2 c d σ)
  have hdiff_J1 : ∀ μ : Fin 4,
      partialDeriv μ (fun y => e.chernJ1 y μ) x =
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
              partialDeriv μ (e.connUp a b ν) x * partialDeriv ρ (e.connUp c d σ) x) +
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
              e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x) := by
    intro μ
    unfold chernJ1
    have hterm : ∀ a b c d ν ρ σ : Fin 4,
        DifferentiableAt ℝ (fun y => leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
          e.connUp a b ν y * partialDeriv ρ (e.connUp c d σ) y) x :=
      fun a b c d ν ρ σ => ((hd1 a b ν).const_mul _).fun_mul (hd2 ρ c d σ)
    rw [partialDeriv_sum Finset.univ μ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
          DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
          DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun ρ _ =>
          DifferentiableAt.fun_sum fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun b _ => DifferentiableAt.fun_sum fun c _ =>
          DifferentiableAt.fun_sum fun d _ => DifferentiableAt.fun_sum fun ν _ =>
          DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun c _ => DifferentiableAt.fun_sum fun d _ =>
          DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun ρ _ =>
          DifferentiableAt.fun_sum fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun d _ => DifferentiableAt.fun_sum fun ν _ =>
          DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun ν _ => DifferentiableAt.fun_sum fun ρ _ =>
          DifferentiableAt.fun_sum fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun ρ _ => DifferentiableAt.fun_sum fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [partialDeriv_mul μ ((hd1 a b ν).const_mul _) (hd2 ρ c d σ),
        partialDeriv_const_mul μ _ (hd1 a b ν)]
  simp_rw [hdiff_J1, Finset.sum_add_distrib]
  rw [(sum_comm_4_1 (fun a b c d μ =>
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            partialDeriv μ (e.connUp a b ν) x * partialDeriv ρ (e.connUp c d σ) x)).symm]
  have hvanish :
      ∑ μ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x = 0 := by
    rw [(sum_comm_4_1 (fun a b c d μ =>
          ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
              e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x)).symm]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    have hneg :
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x =
        - ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x := by
      trans (∑ ν : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x)
      · exact Finset.sum_comm
      trans (∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x)
      · exact Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      trans (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x)
      · exact Finset.sum_comm
      trans (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
          -(leviCivita4 a b c d * leviCivita4 ρ ν μ σ *
            e.connUp a b ν x * partialDeriv ρ (partialDeriv μ (e.connUp c d σ)) x))
      · refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [leviCivita4_swap02 ρ ν μ σ, partialDeriv_comm μ ρ g.isOpen_domain hx (hconn2 c d σ)]
        ring
      · simp only [Finset.sum_neg_distrib]
    linarith
  rw [hvanish, add_zero]

/-- Pure 4D algebraic identity for the 3 Leibniz terms of `∑_μ ∂_μ chernJ2`:
for antisymmetric `W_{abμ} = -W_{baμ}` and `dW_{μabν} = -dW_{μbaν}`,
Term II equals Term I and Term III equals Term II. -/
private theorem chernJ2_leibniz_algebra (η : Fin 4 → ℝ)
    (W : Fin 4 → Fin 4 → Fin 4 → ℝ) (dW : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hW : ∀ a b μ, W a b μ = -W b a μ)
    (hdW : ∀ μ a b ν, dW μ a b ν = -dW μ b a ν) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f *
          (dW μ a b ν * W c f ρ * W f d σ +
           W a b ν * dW μ c f ρ * W f d σ +
           W a b ν * W c f ρ * dW μ f d σ)) =
    3 * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f *
          dW μ a b ν * W c f ρ * W f d σ := by
  have hW_self : ∀ a μ, W a a μ = 0 := fun a μ => by have := hW a a μ; linarith
  have hdW_self : ∀ μ a ν, dW μ a a ν = 0 := fun μ a ν => by have := hdW μ a a ν; linarith
  simp_rw [mul_add, Finset.sum_add_distrib]
  -- Term III = Term II by swapping `c ↔ d` and `ρ ↔ σ`
  have h32 :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (W a b ν * W c f ρ * dW μ f d σ)) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (W a b ν * dW μ c f ρ * W f d σ)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun f _ => ?_
    rw [leviCivita4_swap23 a b d c, leviCivita4_swap23 μ ν σ ρ, hW d f σ, hdW μ f c ρ]
    ring
  -- Term II = Term I
  have h21 :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (W a b ν * dW μ c f ρ * W f d σ)) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (dW μ a b ν * W c f ρ * W f d σ)) := by
    have hrestrict : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ a b c d, G a b c d c = 0) → (∀ a b c d, G a b c d d = 0) →
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * G a b c d f =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 a b c d * (G a b c d a + G a b c d b) := by
      intro G hGc hGd
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      by_cases hbij : Function.Bijective ![a, b, c, d]
      · rw [← Finset.mul_sum]
        refine congrArg (leviCivita4 a b c d * ·) ?_
        have hperm := Fintype.sum_equiv (Equiv.ofBijective ![a, b, c, d] hbij)
          (fun i => G a b c d (![a, b, c, d] i)) (fun f => G a b c d f) (fun _ => rfl)
        rw [← hperm, Fin.sum_univ_four]
        change G a b c d a + G a b c d b + G a b c d c + G a b c d d = G a b c d a + G a b c d b
        rw [hGc a b c d, hGd a b c d]; ring
      · have h0 : leviCivita4 a b c d = 0 := by unfold leviCivita4; rw [dite_eq_right hbij]
        simp [h0]
    let G2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c d f =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * η f * (W a b ν * dW μ c f ρ * W f d σ)
    let G1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c d f =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * η f * (dW μ a b ν * W c f ρ * W f d σ)
    have hL :
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (W a b ν * dW μ c f ρ * W f d σ)) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 a b c d * (G2 a b c d a + G2 a b c d b) := by
      rw [← hrestrict G2
        (fun a b c d => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ =>
          Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun σ _ => by rw [hdW_self μ c ρ]; ring)
        (fun a b c d => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ =>
          Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun σ _ => by rw [hW_self d σ]; ring)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [sum_comm_4_1 (fun μ ν ρ σ f =>
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (W a b ν * dW μ c f ρ * W f d σ))]
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only [G2]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    have hR :
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (dW μ a b ν * W c f ρ * W f d σ)) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 a b c d * (G1 a b c d a + G1 a b c d b) := by
      rw [← hrestrict G1
        (fun a b c d => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ =>
          Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun σ _ => by rw [hW_self c ρ]; ring)
        (fun a b c d => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ =>
          Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun σ _ => by rw [hW_self d σ]; ring)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [sum_comm_4_1 (fun μ ν ρ σ f =>
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (dW μ a b ν * W c f ρ * W f d σ))]
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only [G1]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hL, hR]
    simp_rw [mul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · -- `f = a`: swap `b ↔ c` and `ν ↔ ρ`
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => ?_
      dsimp only [G2, G1]
      rw [leviCivita4_swap12 a c b d, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [show (∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν ρ σ * η a * (W a c ν * dW μ b a ρ * W a d σ)) =
          ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν ρ σ * η a * (W a c ν * dW μ b a ρ * W a d σ) from Finset.sum_comm]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [leviCivita4_swap12 μ ρ ν σ, hW a c ρ, hdW μ b a ν]
      ring
    · -- `f = b`: swap `a ↔ c` and `ν ↔ ρ`
      rw [Finset.sum_comm]
      trans (∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, ∑ d : Fin 4,
          leviCivita4 a b c d * G2 a b c d b)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        dsimp only [G2, G1]
        rw [leviCivita4_swap02 c b a d, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [show (∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * η b * (W c b ν * dW μ a b ρ * W b d σ)) =
            ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * η b * (W c b ν * dW μ a b ρ * W b d σ) from Finset.sum_comm]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [leviCivita4_swap12 μ ρ ν σ, hW c b ρ, hdW μ a b ν]
        ring
  rw [h32, h21]
  have hre :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (dW μ a b ν * W c f ρ * W f d σ)) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * dW μ a b ν * W c f ρ * W f d σ) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [hre]; ring

/-- Divergence of `chernJ2`: equals `3 * ∑ ε_{abcd} ε_{μνρσ} η_f (∂_μ ω^{ab}_ν) ω^{cf}_ρ ω^{fd}_σ`. -/
private theorem sum_partialDeriv_J2 {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2) :
    ∑ μ : Fin 4, partialDeriv μ (fun y => e.chernJ2 y μ) x =
      3 * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x := by
  have he1 : e.IsSmooth 1 := he.of_le (by norm_num)
  have hd : ∀ a b ν : Fin 4, DifferentiableAt ℝ (e.connUp a b ν) x :=
    fun a b ν => e.differentiableAt_connUp hx he a b ν
  have hdiff_J2 : ∀ μ : Fin 4,
      partialDeriv μ (fun y => e.chernJ2 y μ) x =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
              (partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x +
               e.connUp a b ν x * partialDeriv μ (e.connUp c f ρ) x * e.connUp f d σ x +
               e.connUp a b ν x * e.connUp c f ρ x * partialDeriv μ (e.connUp f d σ) x) := by
    intro μ
    unfold chernJ2
    have hterm : ∀ a b c d ν ρ σ f : Fin 4,
        DifferentiableAt ℝ (fun y => leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
          e.connUp a b ν y * e.connUp c f ρ y * e.connUp f d σ y) x :=
      fun a b c d ν ρ σ f => (((hd a b ν).const_mul _).fun_mul (hd c f ρ)).fun_mul (hd f d σ)
    rw [partialDeriv_sum Finset.univ μ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
          DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
          DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun ρ _ =>
          DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun f _ =>
            hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun b _ => DifferentiableAt.fun_sum fun c _ =>
          DifferentiableAt.fun_sum fun d _ => DifferentiableAt.fun_sum fun ν _ =>
          DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun σ _ =>
          DifferentiableAt.fun_sum fun f _ => hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun c _ => DifferentiableAt.fun_sum fun d _ =>
          DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun ρ _ =>
          DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun f _ =>
            hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun d _ => DifferentiableAt.fun_sum fun ν _ =>
          DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun σ _ =>
          DifferentiableAt.fun_sum fun f _ => hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun ν _ => DifferentiableAt.fun_sum fun ρ _ =>
          DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun f _ =>
            hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun ρ _ => DifferentiableAt.fun_sum fun σ _ =>
          DifferentiableAt.fun_sum fun f _ => hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun σ _ => DifferentiableAt.fun_sum fun f _ =>
            hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun f _ => hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [partialDeriv_mul μ (((hd a b ν).const_mul _).fun_mul (hd c f ρ)) (hd f d σ),
        partialDeriv_mul μ ((hd a b ν).const_mul _) (hd c f ρ),
        partialDeriv_const_mul μ _ (hd a b ν)]
    ring
  simp_rw [hdiff_J2]
  rw [(sum_comm_4_1 (fun a b c d μ =>
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            (partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x +
             e.connUp a b ν x * partialDeriv μ (e.connUp c f ρ) x * e.connUp f d σ x +
             e.connUp a b ν x * e.connUp c f ρ x * partialDeriv μ (e.connUp f d σ) x))).symm]
  exact chernJ2_leibniz_algebra (sigDiag 3 s)
    (fun a b ν => e.connUp a b ν x) (fun μ a b ν => partialDeriv μ (e.connUp a b ν) x)
    (fun a b ν => e.connUp_antisymm hx he1 a b ν)
    (fun μ a b ν => e.partialDeriv_connUp_antisymm hx he1 μ a b ν)

/-- **Theorem 2 (Pointwise 4D Chern–Gauss–Bonnet transgression identity)**:
for a `C^3` orthonormal coframe `e` on `g.domain`, the coordinate divergence of the Chern
transgression 4-vector density equals the 4D Pfaffian density:
`∑ μ, ∂_μ (e.chernTransgression · μ) x = e.pfaffianDensity x`. -/
theorem sum_partialDeriv_chernTransgression {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 3) :
    ∑ μ : Fin 4, partialDeriv μ (fun y => e.chernTransgression y μ) x = e.pfaffianDensity x := by
  have he2 : e.IsSmooth 2 := he.of_le (by norm_num)
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have hconn2 : ∀ a b ν : Fin 4, ContDiffOn ℝ 2 (e.connUp a b ν) g.domain :=
    fun a b ν => e.contDiffOn_connUp (k := 2) (h21.symm ▸ he) a b ν
  have hconn1 : ∀ a b ν : Fin 4, ContDiffOn ℝ 1 (e.connUp a b ν) g.domain :=
    fun a b ν => (hconn2 a b ν).of_le (by norm_num)
  have hstep : ∀ μ : Fin 4,
      partialDeriv μ (fun y => e.chernTransgression y μ) x =
        partialDeriv μ (fun y => e.chernJ1 y μ) x +
          (2 / 3 : ℝ) * partialDeriv μ (fun y => e.chernJ2 y μ) x := by
    intro μ
    rw [partialDeriv_congr_on μ g.isOpen_domain hx (fun y hy =>
      e.chernTransgression_eq_J1_add_J2 hy he2 μ)]
    have hdJ1 : DifferentiableAt ℝ (fun y => e.chernJ1 y μ) x := by
      refine differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl ?_
      unfold chernJ1
      refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ContDiffOn.sum fun c _ =>
        ContDiffOn.sum fun d _ => ContDiffOn.sum fun ν _ => ContDiffOn.sum fun ρ _ =>
          ContDiffOn.sum fun σ _ =>
            (contDiffOn_const.mul (hconn1 a b ν)).mul
              (contDiffOn_partialDeriv ρ g.isOpen_domain (hconn2 c d σ))
    have hdJ2 : DifferentiableAt ℝ (fun y => e.chernJ2 y μ) x := by
      refine differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl ?_
      unfold chernJ2
      refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ContDiffOn.sum fun c _ =>
        ContDiffOn.sum fun d _ => ContDiffOn.sum fun ν _ => ContDiffOn.sum fun ρ _ =>
          ContDiffOn.sum fun σ _ => ContDiffOn.sum fun f _ =>
            ((contDiffOn_const.mul (hconn1 a b ν)).mul (hconn1 c f ρ)).mul (hconn1 f d σ)
    rw [partialDeriv_add μ hdJ1 (hdJ2.const_mul _), partialDeriv_const_mul μ _ hdJ2]
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e.sum_partialDeriv_J1 hx he, e.sum_partialDeriv_J2 hx he2,
      e.pfaffianDensity_eq_domega_plus_cubic hx he2]
  ring

/-- Pointwise 4D Chern–Gauss–Bonnet identity in terms of `det(e) * 𝒢`:
`∑ μ, ∂_μ (e.chernTransgression · μ) x = (e.coframe x).det * g.gaussBonnetDensity x`. -/
theorem sum_partialDeriv_chernTransgression_eq_det_mul_gaussBonnet {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 3) :
    ∑ μ : Fin 4, partialDeriv μ (fun y => e.chernTransgression y μ) x =
      (e.coframe x).det * g.gaussBonnetDensity x := by
  rw [e.sum_partialDeriv_chernTransgression hx he,
      e.pfaffianDensity_eq_det_mul_gaussBonnet hx (he.of_le (by norm_num))]

/-- Pointwise 4D Chern–Gauss–Bonnet identity for an oriented coframe (`0 < det e`):
`∑ μ, ∂_μ (e.chernTransgression · μ) x = g.volDensity x * g.gaussBonnetDensity x`. -/
theorem sum_partialDeriv_chernTransgression_eq_volDensity_mul_gaussBonnet {g : MetricField 4}
    {s : ℝ} (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 3)
    (hpos : 0 < (e.coframe x).det) :
    ∑ μ : Fin 4, partialDeriv μ (fun y => e.chernTransgression y μ) x =
      g.volDensity x * g.gaussBonnetDensity x := by
  rw [e.sum_partialDeriv_chernTransgression_eq_det_mul_gaussBonnet hx he,
      e.det_eq_volDensity hx hpos]

/-! ### 5. Integrated 4D Chern–Gauss–Bonnet identity on a coordinate box -/

/-- **Integrated 4D Chern–Gauss–Bonnet identity on a coordinate box**:
for a `C^3` orthonormal coframe `e` on `g.domain` and any coordinate box `Set.Icc a b ⊆ g.domain`
(`a ≤ b`), the integral of `(e.coframe x).det * g.gaussBonnetDensity x` over `Set.Icc a b` equals
the signed sum of boundary face integrals of `e.chernTransgression`. -/
theorem integral_chernGaussBonnet_box {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {a b : Fin 4 → ℝ} (hle : a ≤ b)
    (hbox : Set.Icc a b ⊆ g.domain) (he : e.IsSmooth 3) :
    (∫ x in Set.Icc a b, (e.coframe x).det * g.gaussBonnetDensity x) =
      ∑ i : Fin 4,
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            e.chernTransgression (i.insertNth (b i) y) i) -
         (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            e.chernTransgression (i.insertNth (a i) y) i)) := by
  let f : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i y => e.chernTransgression y i
  have hf_smooth : ∀ i : Fin 4, ContDiffOn ℝ 1 (f i) g.domain :=
    fun i => e.contDiffOn_chernTransgression he i
  have hf_cont : ∀ i : Fin 4, ContinuousOn (f i) (Set.Icc a b) :=
    fun i => (hf_smooth i).continuousOn.mono hbox
  have hf_diff : ∀ x ∈ Set.Icc a b, ∀ i : Fin 4,
      HasFDerivAt (f i) (fderiv ℝ (f i) x) x := fun x hx i =>
    (differentiableAt_of_contDiffOn g.isOpen_domain (hbox hx) le_rfl (hf_smooth i)).hasFDerivAt
  have hdiv_cont : ContinuousOn (fun x => ∑ i : Fin 4, fderiv ℝ (f i) x (Pi.single i 1))
      (Set.Icc a b) := by
    have hdiv_c0 : ContDiffOn ℝ 0 (fun x => ∑ i : Fin 4, partialDeriv i (f i) x) g.domain :=
      ContDiffOn.sum fun i _ => contDiffOn_partialDeriv i g.isOpen_domain (hf_smooth i)
    exact hdiv_c0.continuousOn.mono hbox
  have hdiv_int : MeasureTheory.IntegrableOn
      (fun x => ∑ i : Fin 4, fderiv ℝ (f i) x (Pi.single i 1)) (Set.Icc a b) :=
    hdiv_cont.integrableOn_Icc
  have hcongr :
      (∫ x in Set.Icc a b, (e.coframe x).det * g.gaussBonnetDensity x) =
      (∫ x in Set.Icc a b, ∑ i : Fin 4, fderiv ℝ (f i) x (Pi.single i 1)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simpa [f, partialDeriv] using
      (e.sum_partialDeriv_chernTransgression_eq_det_mul_gaussBonnet (hbox hx) he).symm
  rw [hcongr]
  refine MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle f
    (fun i x => fderiv ℝ (f i) x) ∅ Set.countable_empty hf_cont ?_ hdiv_int
  intro x hx i
  have hx_Icc : x ∈ Set.Icc a b := by
    have hmem : ∀ j : Fin 4, x j ∈ Set.Ioo (a j) (b j) := fun j => hx.1 j (Set.mem_univ j)
    exact ⟨fun j => (hmem j).1.le, fun j => (hmem j).2.le⟩
  exact hf_diff x hx_Icc i

/-- **Integrated 4D Chern–Gauss–Bonnet identity with metric volume density `√|det g|`**:
when `0 < (e.coframe x).det` on `Set.Icc a b ⊆ g.domain`, the integral of
`g.volDensity x * g.gaussBonnetDensity x` over `Set.Icc a b` equals the boundary flux
of `e.chernTransgression`. -/
theorem integral_volDensity_gaussBonnet_box {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {a b : Fin 4 → ℝ} (hle : a ≤ b)
    (hbox : Set.Icc a b ⊆ g.domain) (he : e.IsSmooth 3)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < (e.coframe x).det) :
    (∫ x in Set.Icc a b, g.volDensity x * g.gaussBonnetDensity x) =
      ∑ i : Fin 4,
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            e.chernTransgression (i.insertNth (b i) y) i) -
         (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            e.chernTransgression (i.insertNth (a i) y) i)) := by
  have hcongr :
      (∫ x in Set.Icc a b, g.volDensity x * g.gaussBonnetDensity x) =
      (∫ x in Set.Icc a b, (e.coframe x).det * g.gaussBonnetDensity x) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    rw [e.det_eq_volDensity (hbox hx) (hpos x hx)]
  rw [hcongr]
  exact e.integral_chernGaussBonnet_box hle hbox he

end OrthonormalCoframe

/-! ### 6. Gaussian-normal Myers–Chern boundary density (Theorem 3) -/

/-- `leviCivita3` evaluated on a permutation `π : Equiv.Perm (Fin 3)` equals `sign π`. -/
theorem leviCivita3_perm (π : Equiv.Perm (Fin 3)) :
    leviCivita3 (π 0) (π 1) (π 2) = (Equiv.Perm.sign π : ℝ) := by
  have hf : ![π 0, π 1, π 2] = (π : Fin 3 → Fin 3) := by
    ext i; fin_cases i <;> rfl
  unfold leviCivita3
  rw [dite_eq_left (hf ▸ π.bijective)]
  have heq : Equiv.ofBijective ![π 0, π 1, π 2] (hf ▸ π.bijective) = π :=
    Equiv.ext fun i => congrFun hf i
  rw [heq]

/-- `leviCivita3 0 1 2 = 1`. -/
@[simp]
theorem leviCivita3_012 : leviCivita3 0 1 2 = 1 := by
  simpa using leviCivita3_perm 1

/-- Permuting the 3 arguments of `leviCivita3` by `τ : Equiv.Perm (Fin 3)` multiplies by `sign τ`. -/
theorem leviCivita3_comp_perm (a b c : Fin 3) (τ : Equiv.Perm (Fin 3)) :
    leviCivita3 (![a, b, c] (τ 0)) (![a, b, c] (τ 1)) (![a, b, c] (τ 2)) =
      (Equiv.Perm.sign τ : ℝ) * leviCivita3 a b c := by
  have hvec : ![ ![a, b, c] (τ 0), ![a, b, c] (τ 1), ![a, b, c] (τ 2)] = ![a, b, c] ∘ τ := by
    ext i; fin_cases i <;> rfl
  unfold leviCivita3
  by_cases h : Function.Bijective ![a, b, c]
  · have h' : Function.Bijective (![a, b, c] ∘ τ) := h.comp τ.bijective
    rw [dite_eq_left (hvec ▸ h'), dite_eq_left h]
    have heq : Equiv.ofBijective _ (hvec ▸ h') = (Equiv.ofBijective ![a, b, c] h) * τ :=
      Equiv.ext fun i => congrFun hvec i
    rw [heq, map_mul, Units.val_mul, Int.cast_mul, mul_comm]
  · have h' : ¬Function.Bijective (![a, b, c] ∘ τ) := fun hc =>
      h (by simpa [Function.comp_assoc] using hc.comp τ.symm.bijective)
    rw [dite_eq_right (hvec ▸ h'), dite_eq_right h, mul_zero]

/-- Antisymmetry of `leviCivita3` in slots `(0, 1)`. -/
theorem leviCivita3_swap01 (a b c : Fin 3) :
    leviCivita3 b a c = -leviCivita3 a b c := by
  have h := leviCivita3_comp_perm a b c (Equiv.swap (0 : Fin 3) 1)
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  simpa [hsign, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] using h

/-- Antisymmetry of `leviCivita3` in slots `(1, 2)`. -/
theorem leviCivita3_swap12 (a b c : Fin 3) :
    leviCivita3 a c b = -leviCivita3 a b c := by
  have h := leviCivita3_comp_perm a b c (Equiv.swap (1 : Fin 3) 2)
  have hsign : (Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
    norm_num
  simpa [hsign, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide] using h

/-- Antisymmetry of `leviCivita3` in slots `(0, 2)`. -/
theorem leviCivita3_swap02 (a b c : Fin 3) :
    leviCivita3 c b a = -leviCivita3 a b c := by
  have h := leviCivita3_comp_perm a b c (Equiv.swap (0 : Fin 3) 2)
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
    norm_num
  simpa [hsign, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide] using h

/-- `leviCivita3` vanishes whenever two arguments coincide. -/
theorem leviCivita3_eq_zero_of_eq01 {a b c : Fin 3} (h : a = b) : leviCivita3 a b c = 0 := by
  subst h; have := leviCivita3_swap01 a a c; linarith

/-- `leviCivita3` vanishes whenever the last two arguments coincide. -/
theorem leviCivita3_eq_zero_of_eq12 {a b c : Fin 3} (h : b = c) : leviCivita3 a b c = 0 := by
  subst h; have := leviCivita3_swap12 a b b; linarith

/-- `leviCivita3` vanishes whenever the first and last arguments coincide. -/
theorem leviCivita3_eq_zero_of_eq02 {a b c : Fin 3} (h : a = c) : leviCivita3 a b c = 0 := by
  subst h; have := leviCivita3_swap02 a b a; linarith

/-- Embedding of `leviCivita3` into `leviCivita4` with first slot `0`:
`leviCivita4 0 p.succ q.succ r.succ = leviCivita3 p q r`. -/
theorem leviCivita4_zero_succ (p q r : Fin 3) :
    leviCivita4 0 p.succ q.succ r.succ = leviCivita3 p q r := by
  by_cases hpq : p = q
  · subst hpq
    rw [leviCivita3_eq_zero_of_eq01 rfl]
    have := leviCivita4_swap12 0 p.succ p.succ r.succ; linarith
  by_cases hqr : q = r
  · subst hqr
    rw [leviCivita3_eq_zero_of_eq12 rfl]
    have := leviCivita4_swap23 0 p.succ q.succ q.succ; linarith
  by_cases hpr : p = r
  · subst hpr
    rw [leviCivita3_eq_zero_of_eq02 rfl]
    have h1 := leviCivita4_swap12 0 p.succ q.succ p.succ
    have h2 := leviCivita4_swap23 0 q.succ p.succ p.succ
    linarith
  fin_cases p <;> fin_cases q <;> fin_cases r
  all_goals try contradiction
  · exact leviCivita4_0123.trans leviCivita3_012.symm
  · change leviCivita4 0 1 3 2 = leviCivita3 0 2 1
    rw [leviCivita4_swap23 0 1 2 3, leviCivita3_swap12 0 1 2, leviCivita4_0123, leviCivita3_012]
  · change leviCivita4 0 2 1 3 = leviCivita3 1 0 2
    rw [leviCivita4_swap12 0 1 2 3, leviCivita3_swap01 0 1 2, leviCivita4_0123, leviCivita3_012]
  · change leviCivita4 0 2 3 1 = leviCivita3 1 2 0
    rw [leviCivita4_swap23 0 2 1 3, leviCivita4_swap12 0 1 2 3,
        leviCivita3_swap12 1 0 2, leviCivita3_swap01 0 1 2, leviCivita4_0123, leviCivita3_012]
  · change leviCivita4 0 3 1 2 = leviCivita3 2 0 1
    rw [leviCivita4_swap12 0 1 3 2, leviCivita4_swap23 0 1 2 3,
        leviCivita3_swap01 0 2 1, leviCivita3_swap12 0 1 2, leviCivita4_0123, leviCivita3_012]
  · change leviCivita4 0 3 2 1 = leviCivita3 2 1 0
    rw [leviCivita4_swap12 0 2 3 1, leviCivita4_swap23 0 2 1 3, leviCivita4_swap12 0 1 2 3,
        leviCivita3_swap02 0 1 2, leviCivita4_0123, leviCivita3_012]; ring

/-- Expressing a 3-fold sum weighted by `leviCivita3` as a sum over `Equiv.Perm (Fin 3)`. -/
theorem sum_leviCivita3_mul (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * f i j k =
      ∑ π : Equiv.Perm (Fin 3), (Equiv.Perm.sign π : ℝ) * f (π 0) (π 1) (π 2) := by
  have h1 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * f i j k =
      ∑ g : Fin 3 → Fin 3, leviCivita3 (g 0) (g 1) (g 2) * f (g 0) (g 1) (g 2) := by
    symm
    rw [Fintype.sum_equiv fin3FunEquiv
      (fun g : Fin 3 → Fin 3 => leviCivita3 (g 0) (g 1) (g 2) * f (g 0) (g 1) (g 2))
      (fun x : Fin 3 × Fin 3 × Fin 3 => leviCivita3 x.1 x.2.1 x.2.2 * f x.1 x.2.1 x.2.2)
      (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
  rw [h1]
  have hvan : ∀ g : Fin 3 → Fin 3, ¬Function.Bijective g →
      leviCivita3 (g 0) (g 1) (g 2) * f (g 0) (g 1) (g 2) = 0 := by
    intro g hg
    have hvec : ![g 0, g 1, g 2] = g := by ext i; fin_cases i <;> rfl
    unfold leviCivita3
    rw [dite_eq_right (hvec.symm ▸ hg), zero_mul]
  rw [← Finset.sum_filter_of_ne (p := Function.Bijective)
    (fun g _ hne => by_contra fun hb => hne (hvan g hb))]
  symm
  refine Finset.sum_nbij' (fun π : Equiv.Perm (Fin 3) => (π : Fin 3 → Fin 3))
    (fun g => if h : Function.Bijective g then Equiv.ofBijective g h else 1)
    (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.bijective⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun π _ => by rw [dite_eq_left π.bijective]; exact Equiv.ext fun _ => rfl)
    (fun g hg => by rw [dite_eq_left (Finset.mem_filter.mp hg).2]; rfl)
    (fun π _ => by rw [leviCivita3_perm])

/-- Contraction of `leviCivita3` with three rows of a `3 × 3` matrix gives `leviCivita3 * det`:
`∑ i j k, leviCivita3 i j k * M p i * M q j * M r k = leviCivita3 p q r * M.det`. -/
theorem sum_leviCivita3_matrix_mul (M : Matrix (Fin 3) (Fin 3) ℝ) (p q r : Fin 3) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      leviCivita3 i j k * M p i * M q j * M r k =
    leviCivita3 p q r * M.det := by
  have h1 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita3 i j k * M p i * M q j * M r k =
      ∑ π : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign π : ℝ) * (M p (π 0) * M q (π 1) * M r (π 2)) := by
    have hmul : ∀ i j k : Fin 3,
        leviCivita3 i j k * M p i * M q j * M r k =
        leviCivita3 i j k * (M p i * M q j * M r k) := fun _ _ _ => by ring
    simp_rw [hmul]
    exact sum_leviCivita3_mul (fun i j k => M p i * M q j * M r k)
  rw [h1]
  by_cases hbij : Function.Bijective ![p, q, r]
  · let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![p, q, r] hbij
    have hσ0 : σ 0 = p := rfl
    have hσ1 : σ 1 = q := rfl
    have hσ2 : σ 2 = r := rfl
    have hdet : M.det = ∑ τ : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign τ : ℝ) * (M (σ 0) (τ (σ 0)) * M (σ 1) (τ (σ 1)) * M (σ 2) (τ (σ 2))) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      have hprod := Fintype.prod_equiv σ
        (fun i => M (σ i) (τ (σ i))) (fun i => Mᵀ (τ i) i) (fun _ => rfl)
      rw [← hprod, Fin.prod_univ_three]
    rw [hdet, Finset.mul_sum]
    have hlev : leviCivita3 p q r = (Equiv.Perm.sign σ : ℝ) := by
      rw [← hσ0, ← hσ1, ← hσ2]; exact leviCivita3_perm σ
    rw [hlev]
    refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun π => ?_
    change (Equiv.Perm.sign π : ℝ) * (M p (π 0) * M q (π 1) * M r (π 2)) =
      (Equiv.Perm.sign σ : ℝ) * ((Equiv.Perm.sign (π * σ⁻¹) : ℝ) *
        (M (σ 0) ((π * σ⁻¹) (σ 0)) * M (σ 1) ((π * σ⁻¹) (σ 1)) * M (σ 2) ((π * σ⁻¹) (σ 2))))
    have hsign : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign (π * σ⁻¹) : ℝ) =
        (Equiv.Perm.sign π : ℝ) := by
      rw [map_mul, map_inv, Units.val_mul, Int.cast_mul]
      have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hinv : ((Equiv.Perm.sign σ)⁻¹ : ℤˣ) = Equiv.Perm.sign σ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hinv]
      calc (Equiv.Perm.sign σ : ℝ) * ((Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign σ : ℝ))
          = ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ)) * (Equiv.Perm.sign π : ℝ) := by ring
        _ = (Equiv.Perm.sign π : ℝ) := by rw [hsq, one_mul]
    have hinv : ∀ i, (π * σ⁻¹) (σ i) = π i := fun i => by
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hinv 0, hinv 1, hinv 2, hσ0, hσ1, hσ2, ← hsign]; ring
  · have h0 : leviCivita3 p q r = 0 := by unfold leviCivita3; rw [dite_eq_right hbij]
    rw [h0, zero_mul]
    have hnotinj : ¬Function.Injective ![p, q, r] := fun hi =>
      hbij ⟨hi, Finite.injective_iff_surjective.mp hi⟩
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨u, v, huv_eq, huv_ne⟩ := hnotinj
    have hneg :
        ∑ π : Equiv.Perm (Fin 3),
          (Equiv.Perm.sign π : ℝ) * (M p (π 0) * M q (π 1) * M r (π 2)) =
        - ∑ π : Equiv.Perm (Fin 3),
          (Equiv.Perm.sign π : ℝ) * (M p (π 0) * M q (π 1) * M r (π 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap u v)) _ _ fun π => ?_
      have hsign : (Equiv.Perm.sign (π * Equiv.swap u v) : ℝ) = -(Equiv.Perm.sign π : ℝ) := by
        rw [map_mul, Equiv.Perm.sign_swap huv_ne, Units.val_mul, Int.cast_mul]; norm_num
      have hprod : M p ((π * Equiv.swap u v) 0) * M q ((π * Equiv.swap u v) 1) *
          M r ((π * Equiv.swap u v) 2) = M p (π 0) * M q (π 1) * M r (π 2) := by
        have h1 : M p ((π * Equiv.swap u v) 0) * M q ((π * Equiv.swap u v) 1) *
            M r ((π * Equiv.swap u v) 2) =
            ∏ i : Fin 3, M (![p, q, r] i) (π (Equiv.swap u v i)) := by
          rw [Fin.prod_univ_three]; rfl
        have h2 : M p (π 0) * M q (π 1) * M r (π 2) =
            ∏ i : Fin 3, M (![p, q, r] i) (π i) := by
          rw [Fin.prod_univ_three]; rfl
        rw [h1, h2]
        refine Fintype.prod_equiv (Equiv.swap u v) _ _ fun i => ?_
        refine congrArg (fun x => M x (π (Equiv.swap u v i))) ?_
        by_cases hi : i = u
        · subst hi; simp [huv_eq]
        · by_cases hi' : i = v
          · subst hi'; simp [huv_eq]
          · simp [Equiv.swap_apply_of_ne_of_ne hi hi']
      change (Equiv.Perm.sign π : ℝ) * (M p (π 0) * M q (π 1) * M r (π 2)) =
        -((Equiv.Perm.sign (π * Equiv.swap u v) : ℝ) *
          (M p ((π * Equiv.swap u v) 0) * M q ((π * Equiv.swap u v) 1) *
            M r ((π * Equiv.swap u v) 2)))
      rw [hsign, hprod]; ring
    linarith

/-- Single-index contraction of two 3D Levi-Civita symbols:
`∑ r, leviCivita3 p q r * leviCivita3 p' q' r = δ_{p p'} δ_{q q'} - δ_{p q'} δ_{q p'}`. -/
theorem sum_leviCivita3_contract2 (p q p' q' : Fin 3) :
    ∑ r : Fin 3, leviCivita3 p q r * leviCivita3 p' q' r =
      (if p = p' then (1 : ℝ) else 0) * (if q = q' then 1 else 0) -
      (if p = q' then 1 else 0) * (if q = p' then 1 else 0) := by
  by_cases hpq : p = q
  · subst hpq
    simp only [leviCivita3_eq_zero_of_eq01 rfl, zero_mul, Finset.sum_const_zero]
    by_cases h1 : p = p' <;> by_cases h2 : p = q' <;> simp [h1, h2]
  · have hex : ∃ r₀ : Fin 3, r₀ ≠ p ∧ r₀ ≠ q := by
      fin_cases p <;> fin_cases q
      all_goals try exact absurd rfl hpq
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
    obtain ⟨r₀, hr₀p, hr₀q⟩ := hex
    have huniq : ∀ r : Fin 3, r ≠ r₀ → leviCivita3 p q r = 0 := by
      intro r hr
      have hcase : r = p ∨ r = q := by omega
      rcases hcase with rfl | rfl
      · exact leviCivita3_eq_zero_of_eq02 rfl
      · exact leviCivita3_eq_zero_of_eq12 rfl
    rw [Finset.sum_eq_single r₀ (fun r _ hr => by rw [huniq r hr, zero_mul]) (fun h => absurd (Finset.mem_univ r₀) h)]
    have hbij : Function.Bijective ![p, q, r₀] := by
      have hinj : Function.Injective ![p, q, r₀] := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    have hsq : leviCivita3 p q r₀ * leviCivita3 p q r₀ = 1 := by
      unfold leviCivita3
      rw [dite_eq_left hbij]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective ![p, q, r₀] hbij)) with h | h <;>
        simp [h]
    by_cases hp' : p' = p
    · subst p'
      by_cases hq' : q' = q
      · subst q'
        simp [hsq, hpq]
      · have hq'_case : q' = p ∨ q' = r₀ := by omega
        rcases hq'_case with rfl | rfl
        · rw [leviCivita3_eq_zero_of_eq01 rfl, mul_zero]; simp [Ne.symm hpq]
        · rw [leviCivita3_eq_zero_of_eq12 rfl, mul_zero]; simp [Ne.symm hr₀q, Ne.symm hr₀p]
    · by_cases hp'q : p' = q
      · subst p'
        by_cases hq'p : q' = p
        · subst q'
          rw [leviCivita3_swap01 p q r₀]
          simp [hpq, Ne.symm hpq]
          linarith
        · have hq'_case : q' = q ∨ q' = r₀ := by omega
          rcases hq'_case with rfl | rfl
          · rw [leviCivita3_eq_zero_of_eq01 rfl, mul_zero]; simp [hpq]
          · rw [leviCivita3_eq_zero_of_eq12 rfl, mul_zero]; simp [hpq, Ne.symm hr₀p]
      · have hp'r : p' = r₀ := by omega
        subst p'
        rw [leviCivita3_eq_zero_of_eq02 rfl, mul_zero]
        simp [Ne.symm hr₀p, Ne.symm hr₀q]

/-- `∑ p q r : Fin 3, leviCivita3 p q r * leviCivita3 p q r = 6`. -/
theorem sum_leviCivita3_sq :
    ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * leviCivita3 p q r = 6 := by
  simp_rw [sum_leviCivita3_contract2]
  simp
  norm_num

/-- 3D double-Levi-Civita contraction with a matrix `M` and a doubly-antisymmetric tensor `R`:
`∑ a b d i j k, ε_{abd} ε_{ijk} M_{ai} R_{bdjk} = 2 * (∑ a, M_{aa}) * (∑ b d, R_{bdbd}) - 4 * ∑ a i d, M_{ai} R_{idad}`. -/
private theorem sum_leviCivita3_double_contract (M : Fin 3 → Fin 3 → ℝ)
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hR1 : ∀ b d j k, R d b j k = -R b d j k)
    (hR2 : ∀ b d j k, R b d k j = -R b d j k) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita3 a b d * leviCivita3 i j k * M a i * R b d j k =
    2 * (∑ a : Fin 3, M a a) * (∑ b : Fin 3, ∑ d : Fin 3, R b d b d) -
      4 * ∑ a : Fin 3, ∑ i : Fin 3, ∑ d : Fin 3, M a i * R i d a d := by
  have hsw : ∀ x y z, leviCivita3 x y z = leviCivita3 y z x := fun x y z => by
    rw [leviCivita3_swap01 y x z, leviCivita3_swap12 y z x, neg_neg]
  -- Expand `ε_{abd} ε_{ijk}` via `sum_leviCivita3_contract2` after fixing the 3 cases of `i`
  have heps : ∀ a b d i j k : Fin 3,
      leviCivita3 a b d * leviCivita3 i j k =
        (if a = i then 1 else 0) * ((if b = j then 1 else 0) * (if d = k then 1 else 0) -
          (if b = k then 1 else 0) * (if d = j then 1 else 0)) -
        (if a = j then 1 else 0) * ((if b = i then 1 else 0) * (if d = k then 1 else 0) -
          (if b = k then 1 else 0) * (if d = i then 1 else 0)) +
        (if a = k then 1 else 0) * ((if b = i then 1 else 0) * (if d = j then 1 else 0) -
          (if b = j then 1 else 0) * (if d = i then 1 else 0)) := by
    intro a b d i j k
    by_cases h1 : a = i
    · subst h1
      have h := sum_leviCivita3_contract2 b d j k
      by_cases h2 : a = j
      · subst h2
        rw [leviCivita3_eq_zero_of_eq01 rfl, mul_zero]
        by_cases h3 : a = k <;> simp [h3]
      · by_cases h3 : a = k
        · subst h3
          rw [leviCivita3_eq_zero_of_eq02 rfl, mul_zero]
          simp [h2]
        · have h0 : ∑ r : Fin 3, leviCivita3 b d r * leviCivita3 j k r =
              leviCivita3 b d a * leviCivita3 j k a := by
            refine Finset.sum_eq_single a (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ a) h)
            by_cases hjk : j = k
            · subst hjk; rw [leviCivita3_eq_zero_of_eq01 rfl, mul_zero]
            · have hrjk : r = j ∨ r = k := by omega
              rcases hrjk with rfl | rfl
              · rw [leviCivita3_eq_zero_of_eq02 rfl, mul_zero]
              · rw [leviCivita3_eq_zero_of_eq12 rfl, mul_zero]
          rw [hsw a b d, hsw a j k, ← h0, h]
          simp [h2, h3]
    · by_cases h2 : a = j
      · subst h2
        rw [leviCivita3_swap01 a i k]
        by_cases h3 : a = k
        · subst h3
          rw [leviCivita3_eq_zero_of_eq02 rfl, neg_zero, mul_zero]
          simp [h1]
        · have h0 : ∑ r : Fin 3, leviCivita3 b d r * leviCivita3 i k r =
              leviCivita3 b d a * leviCivita3 i k a := by
            refine Finset.sum_eq_single a (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ a) h)
            by_cases hik : i = k
            · subst hik; rw [leviCivita3_eq_zero_of_eq01 rfl, mul_zero]
            · have hrik : r = i ∨ r = k := by omega
              rcases hrik with rfl | rfl
              · rw [leviCivita3_eq_zero_of_eq02 rfl, mul_zero]
              · rw [leviCivita3_eq_zero_of_eq12 rfl, mul_zero]
          have h := sum_leviCivita3_contract2 b d i k
          rw [mul_neg, hsw a b d, hsw a i k, ← h0, h]
          simp [h1, h3]
      · by_cases h3 : a = k
        · subst h3
          have h0 : ∑ r : Fin 3, leviCivita3 b d r * leviCivita3 i j r =
              leviCivita3 b d a * leviCivita3 i j a := by
            refine Finset.sum_eq_single a (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ a) h)
            by_cases hij : i = j
            · subst hij; rw [leviCivita3_eq_zero_of_eq01 rfl, mul_zero]
            · have hrij : r = i ∨ r = j := by omega
              rcases hrij with rfl | rfl
              · rw [leviCivita3_eq_zero_of_eq02 rfl, mul_zero]
              · rw [leviCivita3_eq_zero_of_eq12 rfl, mul_zero]
          have h := sum_leviCivita3_contract2 b d i j
          rw [hsw a b d, ← h0, h]
          simp [h1, h2]
        · -- `a ∉ {i, j, k}`: in `Fin 3`, `{i, j, k}` cannot be bijective so `leviCivita3 i j k = 0`
          have hzero : leviCivita3 i j k = 0 := by
            have hdup : i = j ∨ j = k ∨ i = k := by omega
            rcases hdup with rfl | rfl | rfl
            · exact leviCivita3_eq_zero_of_eq01 rfl
            · exact leviCivita3_eq_zero_of_eq12 rfl
            · exact leviCivita3_eq_zero_of_eq02 rfl
          rw [hzero, mul_zero]
          simp [h1, h2, h3]
  have hterm : ∀ a b d i j k : Fin 3,
      leviCivita3 a b d * leviCivita3 i j k * M a i * R b d j k =
        ((if a = i then (1 : ℝ) else 0) * ((if b = j then 1 else 0) * (if d = k then 1 else 0) -
          (if b = k then 1 else 0) * (if d = j then 1 else 0)) * M a i * R b d j k) -
        ((if a = j then (1 : ℝ) else 0) * ((if b = i then 1 else 0) * (if d = k then 1 else 0) -
          (if b = k then 1 else 0) * (if d = i then 1 else 0)) * M a i * R b d j k) +
        ((if a = k then (1 : ℝ) else 0) * ((if b = i then 1 else 0) * (if d = j then 1 else 0) -
          (if b = j then 1 else 0) * (if d = i then 1 else 0)) * M a i * R b d j k) := by
    intro a b d i j k; rw [heps a b d i j k]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hT1 :
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (if a = i then (1 : ℝ) else 0) * ((if b = j then 1 else 0) * (if d = k then 1 else 0) -
          (if b = k then 1 else 0) * (if d = j then 1 else 0)) * M a i * R b d j k =
      2 * (∑ a : Fin 3, M a a) * (∑ b : Fin 3, ∑ d : Fin 3, R b d b d) := by
    have hi : ∀ a b d : Fin 3,
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          (if a = i then (1 : ℝ) else 0) * ((if b = j then 1 else 0) * (if d = k then 1 else 0) -
            (if b = k then 1 else 0) * (if d = j then 1 else 0)) * M a i * R b d j k =
        2 * M a a * R b d b d := by
      intro a b d
      rw [Finset.sum_eq_single a (fun i _ hi => by simp [Ne.symm hi]) (fun h => absurd (Finset.mem_univ a) h)]
      simp only [↓reduceIte, one_mul, sub_mul, Finset.sum_sub_distrib]
      have hA : ∑ j : Fin 3, ∑ k : Fin 3,
          (if b = j then (1 : ℝ) else 0) * (if d = k then 1 else 0) * M a a * R b d j k =
          M a a * R b d b d := by
        rw [Finset.sum_eq_single b (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ b) h),
            Finset.sum_eq_single d (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ d) h)]
        simp
      have hB : ∑ j : Fin 3, ∑ k : Fin 3,
          (if b = k then (1 : ℝ) else 0) * (if d = j then 1 else 0) * M a a * R b d j k =
          M a a * R b d d b := by
        rw [Finset.sum_eq_single d (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ d) h),
            Finset.sum_eq_single b (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ b) h)]
        simp
      rw [hA, hB, hR2 b d b d]; ring
    simp_rw [hi]
    rw [show 2 * (∑ a : Fin 3, M a a) = ∑ a : Fin 3, 2 * M a a from Finset.mul_sum ..,
        Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  have hT2 :
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (if a = j then (1 : ℝ) else 0) * ((if b = i then 1 else 0) * (if d = k then 1 else 0) -
          (if b = k then 1 else 0) * (if d = i then 1 else 0)) * M a i * R b d j k =
      2 * ∑ a : Fin 3, ∑ i : Fin 3, ∑ d : Fin 3, M a i * R i d a d := by
    have hinner2 : ∀ a b d i : Fin 3,
        ∑ j : Fin 3, ∑ k : Fin 3,
          (if a = j then (1 : ℝ) else 0) * ((if b = i then 1 else 0) * (if d = k then 1 else 0) -
            (if b = k then 1 else 0) * (if d = i then 1 else 0)) * M a i * R b d j k =
        (if b = i then (1 : ℝ) else 0) * M a i * R b d a d -
        (if d = i then (1 : ℝ) else 0) * M a i * R b d a b := by
      intro a b d i
      rw [Finset.sum_eq_single a (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ a) h)]
      simp only [↓reduceIte, one_mul, sub_mul, Finset.sum_sub_distrib]
      have hA : ∑ k : Fin 3,
          (if b = i then (1 : ℝ) else 0) * (if d = k then 1 else 0) * M a i * R b d a k =
          (if b = i then (1 : ℝ) else 0) * M a i * R b d a d := by
        rw [Finset.sum_eq_single d (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ d) h)]
        simp
      have hB : ∑ k : Fin 3,
          (if b = k then (1 : ℝ) else 0) * (if d = i then 1 else 0) * M a i * R b d a k =
          (if d = i then (1 : ℝ) else 0) * M a i * R b d a b := by
        rw [Finset.sum_eq_single b (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ b) h)]
        simp
      rw [hA, hB]
    simp_rw [hinner2, Finset.sum_sub_distrib]
    have h2A :
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, ∑ i : Fin 3,
          (if b = i then (1 : ℝ) else 0) * M a i * R b d a d =
        ∑ a : Fin 3, ∑ i : Fin 3, ∑ d : Fin 3, M a i * R i d a d := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single b (fun i _ hi => by simp [Ne.symm hi]) (fun h => absurd (Finset.mem_univ b) h)]
      simp
    have h2B :
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, ∑ i : Fin 3,
          (if d = i then (1 : ℝ) else 0) * M a i * R b d a b =
        - ∑ a : Fin 3, ∑ i : Fin 3, ∑ d : Fin 3, M a i * R i d a d := by
      have hstep : ∀ a : Fin 3,
          ∑ b : Fin 3, ∑ d : Fin 3, ∑ i : Fin 3,
            (if d = i then (1 : ℝ) else 0) * M a i * R b d a b =
          - ∑ i : Fin 3, ∑ d : Fin 3, M a i * R i d a d := by
        intro a
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ i) h)]
        simp only [↓reduceIte, one_mul, hR1 i d a d]; ring
      simp_rw [hstep, Finset.sum_neg_distrib]
    rw [h2A, h2B]; ring
  have hT3 :
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (if a = k then (1 : ℝ) else 0) * ((if b = i then 1 else 0) * (if d = j then 1 else 0) -
          (if b = j then 1 else 0) * (if d = i then 1 else 0)) * M a i * R b d j k =
      - (2 * ∑ a : Fin 3, ∑ i : Fin 3, ∑ d : Fin 3, M a i * R i d a d) := by
    rw [← hT2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [hR2 b d k j]; ring
  rw [hT1, hT2, hT3]; ring

namespace GaussianNormalMetric

variable {s : ℝ} (gn : GaussianNormalMetric 3 s)

/-- An orthonormal coframe `e` for a 4D Gaussian-normal metric `gn : GaussianNormalMetric 3 s`
is *adapted* to the hypersurface foliation `{x 0 = const}` if on `gn.domain`:
`e^0_0 = 1`, `e^0_{i+1} = 0`, and `e^{i+1}_0 = 0` for all `i : Fin 3`. -/
def IsAdaptedCoframe (e : OrthonormalCoframe 3 gn.toMetricField s) : Prop :=
  ∀ x ∈ gn.domain,
    e.coframe x 0 0 = 1 ∧
    (∀ i : Fin 3, e.coframe x 0 i.succ = 0) ∧
    (∀ i : Fin 3, e.coframe x i.succ 0 = 0)

/-- The spatial `3 × 3` block of an adapted orthonormal coframe. -/
private def spatialCoframe (e : OrthonormalCoframe 3 gn.toMetricField s) (x : Fin 4 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun p i => e.coframe x p.succ i.succ

private theorem adapted_coframe_eq_block {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) :
    e.coframe x = GaussianNormalMetric.blockMatrix 1 (gn.spatialCoframe e x) := by
  obtain ⟨h00, h0i, hi0⟩ := had x hx
  ext μ ν
  refine Fin.cases ?_ (fun p => ?_) μ <;> refine Fin.cases ?_ (fun i => ?_) ν
  · simp [h00]
  · simp [h0i i]
  · simp [hi0 p]
  · rfl

private theorem adapted_det_eq_spatial_det {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) :
    (e.coframe x).det = (gn.spatialCoframe e x).det := by
  rw [gn.adapted_coframe_eq_block had hx, det_blockMatrix, one_mul]

private theorem adapted_frame_eq_block {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) :
    e.frame x = GaussianNormalMetric.blockMatrix 1 (gn.spatialCoframe e x)⁻¹ := by
  have hdet : IsUnit (gn.spatialCoframe e x).det := by
    rw [← gn.adapted_det_eq_spatial_det had hx]
    exact e.isUnit_det hx
  unfold OrthonormalCoframe.frame
  rw [gn.adapted_coframe_eq_block had hx]
  refine Matrix.inv_eq_right_inv ?_
  rw [blockMatrix_mul, one_mul, Matrix.mul_nonsing_inv _ hdet, blockMatrix_one]

private theorem adapted_frame_00 {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) :
    e.frame x 0 0 = 1 := by
  rw [gn.adapted_frame_eq_block had hx]; rfl

private theorem adapted_frame_0i {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (p : Fin 3) :
    e.frame x 0 p.succ = 0 := by
  rw [gn.adapted_frame_eq_block had hx]; rfl

private theorem adapted_frame_i0 {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (i : Fin 3) :
    e.frame x i.succ 0 = 0 := by
  rw [gn.adapted_frame_eq_block had hx]; rfl

private theorem adapted_det_eq_sqrt_h {e : OrthonormalCoframe 3 gn.toMetricField s}
    {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (hpos : 0 < (e.coframe x).det) :
    (e.coframe x).det = Real.sqrt |(gn.h x).det| := by
  rw [e.det_eq_volDensity hx hpos]
  unfold MetricField.volDensity
  change Real.sqrt |(blockMatrix s (gn.h x)).det| = Real.sqrt |(gn.h x).det|
  rw [det_blockMatrix, abs_mul]
  have habs : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 := by rw [sq_abs]; exact gn.hs
    nlinarith [abs_nonneg s]
  rw [habs, one_mul]

private theorem adapted_sum_coframe_frame {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (p q : Fin 3) :
    ∑ i : Fin 3, e.coframe x p.succ i.succ * e.frame x i.succ q.succ =
      if p = q then 1 else 0 := by
  have h := e.sum_coframe_mul_frame hx p.succ q.succ
  rw [Fin.sum_univ_succ, (had x hx).2.2 p, zero_mul, zero_add] at h
  simpa [Fin.succ_inj] using h

private theorem adapted_sum_frame_coframe {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (i j : Fin 3) :
    ∑ p : Fin 3, e.frame x i.succ p.succ * e.coframe x p.succ j.succ =
      if i = j then 1 else 0 := by
  have h := e.sum_frame_mul_coframe hx i.succ j.succ
  rw [Fin.sum_univ_succ, gn.adapted_frame_i0 had hx i, zero_mul, zero_add] at h
  simpa [Fin.succ_inj] using h

private theorem adapted_inv_metric_eq {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (i j : Fin 3) :
    ∑ p : Fin 3, e.frame x i.succ p.succ * e.frame x j.succ p.succ = gn.hInv x i j := by
  have h := e.inv_metric_eq hx i.succ j.succ
  rw [gn.toMetricField_inv_ij hx i j, Fin.sum_univ_succ, gn.adapted_frame_i0 had hx i,
      mul_zero, zero_mul, zero_add] at h
  have hsig : ∀ p : Fin 3, sigDiag 3 s p.succ * e.frame x i.succ p.succ * e.frame x j.succ p.succ =
      e.frame x i.succ p.succ * e.frame x j.succ p.succ := fun p => by
    simp [sigDiag]
  simpa [hsig] using h.symm

private theorem adapted_frame_eq_sum_coframe_hInv {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (c r : Fin 3) :
    e.frame x c.succ r.succ = ∑ d : Fin 3, e.coframe x r.succ d.succ * gn.hInv x d c := by
  calc
    e.frame x c.succ r.succ
      = ∑ u : Fin 3, (if r = u then (1 : ℝ) else 0) * e.frame x c.succ u.succ := by simp
    _ = ∑ u : Fin 3, (∑ d : Fin 3, e.coframe x r.succ d.succ * e.frame x d.succ u.succ) *
          e.frame x c.succ u.succ := by
        refine Finset.sum_congr rfl fun u _ => by rw [gn.adapted_sum_coframe_frame had hx r u]
    _ = ∑ d : Fin 3, e.coframe x r.succ d.succ *
          (∑ u : Fin 3, e.frame x d.succ u.succ * e.frame x c.succ u.succ) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ d : Fin 3, e.coframe x r.succ d.succ * gn.hInv x d c := by
        refine Finset.sum_congr rfl fun d _ => by rw [gn.adapted_inv_metric_eq had hx d c]

/-- For an adapted coframe, `ω^0_{p+1, i+1} = -s * ∑ m, e^{p+1}_{m+1} K^m_i`. -/
private theorem adapted_connForm_0_succ_succ {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (p i : Fin 3) :
    e.connForm 0 p.succ i.succ x =
      -s * ∑ m : Fin 3, e.coframe x p.succ m.succ * gn.extCurvMixed m i x := by
  unfold OrthonormalCoframe.connForm
  rw [Fin.sum_univ_succ, (had x hx).1, one_mul]
  have htail : ∑ l : Fin 3, e.coframe x 0 l.succ *
      (partialDeriv i.succ (fun y => e.frame y l.succ p.succ) x +
        ∑ ρ : Fin 4, gn.toMetricField.christoffel l.succ i.succ ρ x * e.frame x ρ p.succ) = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [(had x hx).2.1 l, zero_mul]
  rw [htail, add_zero]
  have hderiv : partialDeriv i.succ (fun y => e.frame y 0 p.succ) x = 0 := by
    rw [partialDeriv_congr_on i.succ gn.isOpen_domain hx (fun y hy => gn.adapted_frame_0i had hy p)]
    exact partialDeriv_const i.succ 0 x
  rw [hderiv, zero_add, Fin.sum_univ_succ, gn.christoffel_0i0 hx i, zero_mul, zero_add]
  have h1 :
      ∑ l : Fin 3, gn.toMetricField.christoffel 0 i.succ l.succ x * e.frame x l.succ p.succ =
      -s * ∑ l : Fin 3, gn.extCurv i l x * e.frame x l.succ p.succ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by rw [gn.christoffel_0ij hx i l]; ring
  rw [h1]
  refine congrArg (-s * ·) ?_
  calc
    ∑ l : Fin 3, gn.extCurv i l x * e.frame x l.succ p.succ
      = ∑ l : Fin 3, gn.extCurv i l x *
          ∑ m : Fin 3, e.coframe x p.succ m.succ * gn.hInv x m l := by
        refine Finset.sum_congr rfl fun l _ => by rw [gn.adapted_frame_eq_sum_coframe_hInv had hx l p]
    _ = ∑ m : Fin 3, e.coframe x p.succ m.succ *
          ∑ l : Fin 3, gn.hInv x m l * gn.extCurv l i x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        refine Finset.sum_congr rfl fun l _ => by rw [gn.extCurv_symm hx i l]; ring
    _ = ∑ m : Fin 3, e.coframe x p.succ m.succ * gn.extCurvMixed m i x := rfl

/-- For an adapted coframe, `ω^{0, p+1}_{i+1} = -s * ∑ m, e^{p+1}_{m+1} K^m_i`. -/
private theorem adapted_connUp_0_succ_succ {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (p i : Fin 3) :
    e.connUp 0 p.succ i.succ x =
      -s * ∑ m : Fin 3, e.coframe x p.succ m.succ * gn.extCurvMixed m i x := by
  unfold OrthonormalCoframe.connUp
  simp only [sigDiag, Fin.cases_succ, one_mul]
  exact gn.adapted_connForm_0_succ_succ had hx p i

/-- For an adapted coframe, `ω^{q+1, 0}_{j+1} = s * ∑ m, e^{q+1}_{m+1} K^m_j`. -/
private theorem adapted_connUp_succ_0_succ {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 1)
    (q j : Fin 3) :
    e.connUp q.succ 0 j.succ x =
      s * ∑ m : Fin 3, e.coframe x q.succ m.succ * gn.extCurvMixed m j x := by
  rw [e.connUp_antisymm hx he q.succ 0 j.succ, gn.adapted_connUp_0_succ_succ had hx q j]
  ring

/-- Spatial curvature 2-form decomposition for an adapted coframe via the Gauss equation:
`Ω^{q+1, r+1}_{j+1, k+1} = \hat{Ω}^{qr}_{jk} + s * (K^q_k K^r_j - K^q_j K^r_k)`. -/
private theorem adapted_curvForm_succ_succ {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2)
    (q r j k : Fin 3) :
    sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
        e.coframe x q.succ a.succ * e.coframe x r.succ d.succ *
          gn.hInv x d b * (gn.sliceMetric (x 0)).riemann a b j k (Fin.tail x)) +
      s * ((∑ m : Fin 3, e.coframe x q.succ m.succ * gn.extCurvMixed m k x) *
           (∑ m : Fin 3, e.coframe x r.succ m.succ * gn.extCurvMixed m j x) -
           (∑ m : Fin 3, e.coframe x q.succ m.succ * gn.extCurvMixed m j x) *
           (∑ m : Fin 3, e.coframe x r.succ m.succ * gn.extCurvMixed m k x)) := by
  simp only [sigDiag, Fin.cases_succ, one_mul]
  rw [e.curvForm_eq_riemann hx he q.succ r.succ j.succ k.succ, Fin.sum_univ_succ]
  have h0 : ∑ σ : Fin 4, e.coframe x q.succ 0 * gn.toMetricField.riemann 0 σ j.succ k.succ x *
      e.frame x σ r.succ = 0 :=
    Finset.sum_eq_zero fun σ _ => by rw [(had x hx).2.2 q, zero_mul, zero_mul]
  rw [h0, zero_add]
  have hinner : ∀ a : Fin 3,
      ∑ σ : Fin 4, e.coframe x q.succ a.succ * gn.toMetricField.riemann a.succ σ j.succ k.succ x *
        e.frame x σ r.succ =
      ∑ b : Fin 3, e.coframe x q.succ a.succ * e.frame x b.succ r.succ *
        ((gn.sliceMetric (x 0)).riemann a b j k (Fin.tail x) +
          s * (gn.extCurvMixed a k x * gn.extCurv b j x -
               gn.extCurvMixed a j x * gn.extCurv b k x)) := by
    intro a
    rw [Fin.sum_univ_succ, gn.adapted_frame_0i had hx r, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [gn.gauss_equation_riemann hx (e.metric_isSmooth he) a b j k]; ring
  simp_rw [hinner, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [gn.adapted_frame_eq_sum_coframe_hInv had hx b r, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by ring
  · have hK : ∀ u : Fin 3,
        ∑ b : Fin 3, e.frame x b.succ r.succ * gn.extCurv b u x =
        ∑ m : Fin 3, e.coframe x r.succ m.succ * gn.extCurvMixed m u x := by
      intro u
      calc
        ∑ b : Fin 3, e.frame x b.succ r.succ * gn.extCurv b u x
          = ∑ b : Fin 3, (∑ m : Fin 3, e.coframe x r.succ m.succ * gn.hInv x m b) *
              gn.extCurv b u x := by
            refine Finset.sum_congr rfl fun b _ => by rw [gn.adapted_frame_eq_sum_coframe_hInv had hx b r]
        _ = ∑ m : Fin 3, e.coframe x r.succ m.succ *
              ∑ b : Fin 3, gn.hInv x m b * gn.extCurv b u x := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ m : Fin 3, e.coframe x r.succ m.succ * gn.extCurvMixed m u x := rfl
    have hsplit :
        ∑ a : Fin 3, ∑ b : Fin 3,
          e.coframe x q.succ a.succ * e.frame x b.succ r.succ *
            (s * (gn.extCurvMixed a k x * gn.extCurv b j x -
                  gn.extCurvMixed a j x * gn.extCurv b k x)) =
        s * ((∑ a : Fin 3, e.coframe x q.succ a.succ * gn.extCurvMixed a k x) *
             (∑ b : Fin 3, e.frame x b.succ r.succ * gn.extCurv b j x) -
             (∑ a : Fin 3, e.coframe x q.succ a.succ * gn.extCurvMixed a j x) *
             (∑ b : Fin 3, e.frame x b.succ r.succ * gn.extCurv b k x)) := by
      have hterm : ∀ a b : Fin 3,
          e.coframe x q.succ a.succ * e.frame x b.succ r.succ *
            (s * (gn.extCurvMixed a k x * gn.extCurv b j x -
                  gn.extCurvMixed a j x * gn.extCurv b k x)) =
          s * ((e.coframe x q.succ a.succ * gn.extCurvMixed a k x) *
               (e.frame x b.succ r.succ * gn.extCurv b j x) -
               (e.coframe x q.succ a.succ * gn.extCurvMixed a j x) *
               (e.frame x b.succ r.succ * gn.extCurv b k x)) := fun _ _ => by ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsplit, hK j, hK k]

/-- The Myers–Chern relative transgression normal density `Q^0(ω, \hat{ω})` on a hypersurface
slice `{x 0 = const}` for an adapted orthonormal coframe `e` of `gn : GaussianNormalMetric 3 s`:
`Q^0 = 2 ∑ ε_{pqr} ε_{ijk} ω^{0, p+1}_{i+1} (Ω^{q+1, r+1}_{j+1, k+1} - (4/3) s ω^{q+1, 0}_{j+1} ω^{0, r+1}_{k+1})`. -/
noncomputable def myersTransgression (e : OrthonormalCoframe 3 gn.toMetricField s)
    (x : Fin 4 → ℝ) : ℝ :=
  2 * ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      leviCivita3 p q r * leviCivita3 i j k *
        (sigDiag 3 s p.succ * e.connForm 0 p.succ i.succ x) *
        ((sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x) -
         (4 / 3 : ℝ) * sigDiag 3 s 0 *
           (sigDiag 3 s 0 * e.connForm q.succ 0 j.succ x) *
           (sigDiag 3 s r.succ * e.connForm 0 r.succ k.succ x))

/-- The spatial boundary 3-vector density whose spatial divergence accounts for the difference
between `e.chernTransgression x 0` and `gn.myersTransgression e x`:
`F^j = 2 ∑ ε_{pqr} ε_{ijk} ω^{q+1, r+1}_{i+1} ω^{0, p+1}_{k+1}`. -/
noncomputable def myersSpatialFlux (e : OrthonormalCoframe 3 gn.toMetricField s)
    (x : Fin 4 → ℝ) (j : Fin 3) : ℝ :=
  2 * ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
    leviCivita3 p q r * leviCivita3 i j k *
      (sigDiag 3 s r.succ * e.connForm q.succ r.succ i.succ x) *
      (sigDiag 3 s p.succ * e.connForm 0 p.succ k.succ x)

/-- Splitting a 4D sum weighted by `leviCivita4 a b c d` into the 4 cases where one index is `0`. -/
private theorem sum_leviCivita4_split0 (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 a b c d * F a b c d =
      (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F 0 p.succ q.succ r.succ) -
      (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ 0 q.succ r.succ) +
      (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ 0 r.succ) -
      (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ r.succ 0) := by
  have hzero_all : ∀ p q r t : Fin 3, leviCivita4 p.succ q.succ r.succ t.succ = 0 := by
    intro p q r t
    have hnot : ¬Function.Bijective ![p.succ, q.succ, r.succ, t.succ] := fun hb => by
      obtain ⟨i, hi⟩ := hb.2 0
      fin_cases i <;> exact Fin.succ_ne_zero _ hi
    unfold leviCivita4; rw [dite_eq_right hnot]
  have h10 : ∀ p q r : Fin 3, leviCivita4 p.succ 0 q.succ r.succ = -leviCivita3 p q r := fun p q r => by
    rw [leviCivita4_swap01 0 p.succ q.succ r.succ, leviCivita4_zero_succ]
  have h20 : ∀ p q r : Fin 3, leviCivita4 p.succ q.succ 0 r.succ = leviCivita3 p q r := fun p q r => by
    rw [leviCivita4_swap12 p.succ 0 q.succ r.succ, h10]; ring
  have h30 : ∀ p q r : Fin 3, leviCivita4 p.succ q.succ r.succ 0 = -leviCivita3 p q r := fun p q r => by
    rw [leviCivita4_swap23 p.succ q.succ 0 r.succ, h20]
  have h00_b : ∀ c d : Fin 4, leviCivita4 0 0 c d = 0 := fun c d => by
    have := leviCivita4_swap01 0 0 c d; linarith
  have h00_c : ∀ b d : Fin 4, leviCivita4 0 b 0 d = 0 := fun b d => by
    have := leviCivita4_swap02 0 b 0 d; linarith
  have h00_d : ∀ b c : Fin 4, leviCivita4 0 b c 0 = 0 := fun b c => by
    have h1 := leviCivita4_swap02 0 b c 0
    have h2 := leviCivita4_swap23 c b 0 0
    linarith
  have h01_c : ∀ a d : Fin 4, leviCivita4 a 0 0 d = 0 := fun a d => by
    have := leviCivita4_swap12 a 0 0 d; linarith
  have h01_d : ∀ a c : Fin 4, leviCivita4 a 0 c 0 = 0 := fun a c => by
    have h1 := leviCivita4_swap12 a 0 c 0
    have h2 := leviCivita4_swap23 a c 0 0
    linarith
  have h02_d : ∀ a b : Fin 4, leviCivita4 a b 0 0 = 0 := fun a b => by
    have := leviCivita4_swap23 a b 0 0; linarith
  rw [Fin.sum_univ_succ]
  -- `a = 0` term
  have hA0 :
      ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 0 b c d * F 0 b c d =
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F 0 p.succ q.succ r.succ := by
    rw [Fin.sum_univ_succ]
    simp only [h00_b, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [h00_c, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fin.sum_univ_succ, h00_d, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun r _ => by rw [leviCivita4_zero_succ]
  -- `a = p.succ` term
  have hAs : ∀ p : Fin 3,
      ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 p.succ b c d * F p.succ b c d =
      -(∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ 0 q.succ r.succ) +
       (∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ 0 r.succ) -
       (∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ r.succ 0) := by
    intro p
    rw [Fin.sum_univ_succ]
    have hB0 :
        ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 p.succ 0 c d * F p.succ 0 c d =
        - ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ 0 q.succ r.succ := by
      rw [Fin.sum_univ_succ]
      simp only [h01_c, zero_mul, Finset.sum_const_zero, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fin.sum_univ_succ, h01_d, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun r _ => by rw [h10]; ring
    have hBs : ∀ q : Fin 3,
        ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 p.succ q.succ c d * F p.succ q.succ c d =
        (∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ 0 r.succ) -
        (∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ r.succ 0) := by
      intro q
      rw [Fin.sum_univ_succ]
      have hC0 : ∑ d : Fin 4, leviCivita4 p.succ q.succ 0 d * F p.succ q.succ 0 d =
          ∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ 0 r.succ := by
        rw [Fin.sum_univ_succ, h02_d, zero_mul, zero_add]
        exact Finset.sum_congr rfl fun r _ => by rw [h20]
      have hCs : ∑ r : Fin 3, ∑ d : Fin 4,
            leviCivita4 p.succ q.succ r.succ d * F p.succ q.succ r.succ d =
          - ∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ r.succ 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fin.sum_univ_succ]
        simp only [hzero_all, zero_mul, Finset.sum_const_zero, add_zero, h30]; ring
      rw [hC0, hCs]; ring
    rw [hB0]; simp_rw [hBs, Finset.sum_sub_distrib]; ring
  rw [hA0]
  simp_rw [hAs, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- Splitting a 3-fold sum weighted by `leviCivita4 0 ν ρ σ` into a 3D sum weighted by `leviCivita3`. -/
private theorem sum_leviCivita4_zero_spatial (F : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 0 ν ρ σ * F ν ρ σ =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * F i.succ j.succ k.succ := by
  have h00_b : ∀ c d : Fin 4, leviCivita4 0 0 c d = 0 := fun c d => by
    have := leviCivita4_swap01 0 0 c d; linarith
  have h00_c : ∀ b d : Fin 4, leviCivita4 0 b 0 d = 0 := fun b d => by
    have := leviCivita4_swap02 0 b 0 d; linarith
  have h00_d : ∀ b c : Fin 4, leviCivita4 0 b c 0 = 0 := fun b c => by
    have h1 := leviCivita4_swap02 0 b c 0
    have h2 := leviCivita4_swap23 c b 0 0
    linarith
  rw [Fin.sum_univ_succ]
  simp only [h00_b, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [h00_c, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_succ, h00_d, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun k _ => by rw [leviCivita4_zero_succ]

/-- **Decomposition of the normal Chern transgression component**:
for any `C^2` orthonormal coframe `e` of `gn : GaussianNormalMetric 3 s`, the `0`-component
`e.chernTransgression x 0` equals the Myers–Chern relative transgression density
`gn.myersTransgression e x` plus the spatial divergence `∑ j, ∂_{j+1} (gn.myersSpatialFlux e · j) x`. -/
theorem chernTransgression_zero_eq_myersTransgression_add_div
    (e : OrthonormalCoframe 3 gn.toMetricField s) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain)
    (he : e.IsSmooth 2) :
    e.chernTransgression x 0 =
      gn.myersTransgression e x +
        ∑ j : Fin 3, partialDeriv j.succ (fun y => gn.myersSpatialFlux e y j) x := by
  have he1 : e.IsSmooth 1 := he.of_le (by norm_num)
  have hanti : ∀ a b μ, e.connUp a b μ x = -e.connUp b a μ x :=
    fun a b μ => e.connUp_antisymm hx he1 a b μ
  have hdanti : ∀ μ a b ν, partialDeriv μ (e.connUp a b ν) x = -partialDeriv μ (e.connUp b a ν) x :=
    fun μ a b ν => e.partialDeriv_connUp_antisymm hx he1 μ a b ν
  have hself : ∀ a μ, e.connUp a a μ x = 0 := fun a μ => by have := hanti a a μ; linarith
  -- Abbreviations for the 3 core 3D sums
  let D : ℝ := ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    leviCivita3 p q r * leviCivita3 i j k *
      e.connUp 0 p.succ i.succ x * partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x
  let D' : ℝ := ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    leviCivita3 p q r * leviCivita3 i j k *
      e.connUp q.succ r.succ i.succ x * partialDeriv j.succ (e.connUp 0 p.succ k.succ) x
  let T0 : ℝ := ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    leviCivita3 p q r * leviCivita3 i j k * s *
      e.connUp 0 p.succ i.succ x * e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x
  let Tsp : ℝ := ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    ∑ m : Fin 3, leviCivita3 p q r * leviCivita3 i j k *
      e.connUp 0 p.succ i.succ x * e.connUp q.succ m.succ j.succ x * e.connUp m.succ r.succ k.succ x
  -- Step 1: `e.chernJ1 x 0 = 2 * D + 2 * D'`
  have hJ1 : e.chernJ1 x 0 = 2 * D + 2 * D' := by
    unfold OrthonormalCoframe.chernJ1
    have hre : ∀ a b c d : Fin 4,
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 0 ν ρ σ *
            e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x =
        leviCivita4 a b c d *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp a b i.succ x * partialDeriv j.succ (e.connUp c d k.succ) x := by
      intro a b c d
      trans (leviCivita4 a b c d *
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 0 ν ρ σ * (e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x))
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
      · rw [sum_leviCivita4_zero_spatial]
        refine congrArg (leviCivita4 a b c d * ·) (Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)
    have hre' :
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 0 ν ρ σ *
              e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 a b c d *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k * e.connUp a b i.succ x * partialDeriv j.succ (e.connUp c d k.succ) x :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hre a b c d
    rw [hre', sum_leviCivita4_split0]
    have h1 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp 0 p.succ i.succ x *
              partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x = D := by
      dsimp only [D]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have h2 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp p.succ 0 i.succ x *
              partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x = -D := by
      dsimp only [D]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hanti p.succ 0 i.succ]; ring
    have h3 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp p.succ q.succ i.succ x *
              partialDeriv j.succ (e.connUp 0 r.succ k.succ) x = D' := by
      dsimp only [D']
      -- Cyclic relabeling `(p, q, r) ↦ (q, r, p)` preserves `leviCivita3`
      trans (∑ q : Fin 3, ∑ p : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp p.succ q.succ i.succ x *
              partialDeriv j.succ (e.connUp 0 r.succ k.succ) x)
      · exact Finset.sum_comm
      trans (∑ q : Fin 3, ∑ r : Fin 3, ∑ p : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp p.succ q.succ i.succ x *
              partialDeriv j.succ (e.connUp 0 r.succ k.succ) x)
      · exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
      have hcyc : leviCivita3 q r p = leviCivita3 p q r := by
        rw [leviCivita3_swap01 r q p, leviCivita3_swap02 p q r]; ring
      rw [hcyc, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have h4 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp p.succ q.succ i.succ x *
              partialDeriv j.succ (e.connUp r.succ 0 k.succ) x = -D' := by
      rw [← h3, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_neg]; refine congrArg (leviCivita3 p q r * ·) ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hdanti j.succ r.succ 0 k.succ]; ring
    rw [h1, h2, h3, h4]; ring
  -- Step 2: `∑ j, ∂_{j+1} (gn.myersSpatialFlux e · j) x = -2 * D + 2 * D'`
  have hdivFlux :
      ∑ j : Fin 3, partialDeriv j.succ (fun y => gn.myersSpatialFlux e y j) x = -2 * D + 2 * D' := by
    have hd : ∀ a b ν : Fin 4, DifferentiableAt ℝ (e.connUp a b ν) x :=
      fun a b ν => e.differentiableAt_connUp hx he a b ν
    have hj : ∀ j : Fin 3,
        partialDeriv j.succ (fun y => gn.myersSpatialFlux e y j) x =
        2 * (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            partialDeriv j.succ (e.connUp q.succ r.succ i.succ) x * e.connUp 0 p.succ k.succ x) +
        2 * (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            e.connUp q.succ r.succ i.succ x * partialDeriv j.succ (e.connUp 0 p.succ k.succ) x) := by
      intro j
      unfold myersSpatialFlux
      have hterm : ∀ p q r i k : Fin 3,
          DifferentiableAt ℝ (fun y => leviCivita3 p q r * leviCivita3 i j k *
            e.connUp q.succ r.succ i.succ y * e.connUp 0 p.succ k.succ y) x :=
        fun p q r i k => ((hd q.succ r.succ i.succ).const_mul _).fun_mul (hd 0 p.succ k.succ)
      change partialDeriv j.succ (fun y => 2 * ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
        ∑ i : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k *
          e.connUp q.succ r.succ i.succ y * e.connUp 0 p.succ k.succ y) x = _
      rw [partialDeriv_const_mul j.succ 2 (DifferentiableAt.fun_sum fun p _ =>
            DifferentiableAt.fun_sum fun q _ => DifferentiableAt.fun_sum fun r _ =>
            DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun k _ => hterm p q r i k),
          ← mul_add]
      refine congrArg (2 * ·) ?_
      rw [partialDeriv_sum Finset.univ j.succ (fun p _ =>
            DifferentiableAt.fun_sum fun q _ => DifferentiableAt.fun_sum fun r _ =>
            DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun k _ => hterm p q r i k),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [partialDeriv_sum Finset.univ j.succ (fun q _ =>
            DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun i _ =>
            DifferentiableAt.fun_sum fun k _ => hterm p q r i k),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [partialDeriv_sum Finset.univ j.succ (fun r _ =>
            DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun k _ => hterm p q r i k),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [partialDeriv_sum Finset.univ j.succ (fun i _ =>
            DifferentiableAt.fun_sum fun k _ => hterm p q r i k),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialDeriv_sum Finset.univ j.succ (fun k _ => hterm p q r i k),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [partialDeriv_mul j.succ ((hd q.succ r.succ i.succ).const_mul _) (hd 0 p.succ k.succ),
          partialDeriv_const_mul j.succ _ (hd q.succ r.succ i.succ)]
    simp_rw [hj, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcomm_j : ∀ F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
        (∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, F p q r i j k) =
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F p q r i j k := by
      intro F
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      exact Finset.sum_comm
    rw [hcomm_j (fun p q r i j k => leviCivita3 p q r * leviCivita3 i j k *
          partialDeriv j.succ (e.connUp q.succ r.succ i.succ) x * e.connUp 0 p.succ k.succ x),
        hcomm_j (fun p q r i j k => leviCivita3 p q r * leviCivita3 i j k *
          e.connUp q.succ r.succ i.succ x * partialDeriv j.succ (e.connUp 0 p.succ k.succ) x)]
    have hswap_ik :
        (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            partialDeriv j.succ (e.connUp q.succ r.succ i.succ) x * e.connUp 0 p.succ k.succ x) = -D := by
      dsimp only [D]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      trans (∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            partialDeriv j.succ (e.connUp q.succ r.succ i.succ) x * e.connUp 0 p.succ k.succ x)
      · exact Finset.sum_comm
      trans (∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            partialDeriv j.succ (e.connUp q.succ r.succ i.succ) x * e.connUp 0 p.succ k.succ x)
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [leviCivita3_swap02 i j k]; ring
    rw [hswap_ik]; dsimp only [D']; ring
  -- Step 3: `e.chernJ2 x 0 = 2 * T0 + 6 * Tsp`
  have hJ2 : e.chernJ2 x 0 = 2 * T0 + 6 * Tsp := by
    unfold OrthonormalCoframe.chernJ2
    have hre : ∀ a b c d : Fin 4,
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 0 ν ρ σ * sigDiag 3 s f *
            e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x =
        leviCivita4 a b c d *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
            leviCivita3 i j k * sigDiag 3 s f *
              e.connUp a b i.succ x * e.connUp c f j.succ x * e.connUp f d k.succ x := by
      intro a b c d
      trans (leviCivita4 a b c d *
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 0 ν ρ σ * (∑ f : Fin 4,
            sigDiag 3 s f * e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x))
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
      · rw [sum_leviCivita4_zero_spatial]
        refine congrArg (leviCivita4 a b c d * ·) (Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
    have hre' :
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
            leviCivita4 a b c d * leviCivita4 0 ν ρ σ * sigDiag 3 s f *
              e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 a b c d *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
              leviCivita3 i j k * sigDiag 3 s f *
                e.connUp a b i.succ x * e.connUp c f j.succ x * e.connUp f d k.succ x :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hre a b c d
    rw [hre', sum_leviCivita4_split0]
    have h1 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
            leviCivita3 i j k * sigDiag 3 s f *
              e.connUp 0 p.succ i.succ x * e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x =
        T0 + Tsp := by
      dsimp only [T0, Tsp]
      have hsplitf : ∀ p q r i j k : Fin 3,
          ∑ f : Fin 4, leviCivita3 i j k * sigDiag 3 s f *
            e.connUp 0 p.succ i.succ x * e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x =
          leviCivita3 i j k * s *
            e.connUp 0 p.succ i.succ x * e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x +
          ∑ m : Fin 3, leviCivita3 i j k *
            e.connUp 0 p.succ i.succ x * e.connUp q.succ m.succ j.succ x * e.connUp m.succ r.succ k.succ x := by
        intro p q r i j k
        rw [Fin.sum_univ_succ]
        simp only [sigDiag, Fin.cases_zero, Fin.cases_succ, mul_one]
      simp_rw [hsplitf, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    have h2 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
            leviCivita3 i j k * sigDiag 3 s f *
              e.connUp p.succ 0 i.succ x * e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x =
        -(T0 + Tsp) := by
      rw [← h1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_neg]; refine congrArg (leviCivita3 p q r * ·) ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun f _ => ?_
      rw [hanti p.succ 0 i.succ]; ring
    -- `c = 0` term equals `2 * Tsp`
    have h3 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
            leviCivita3 i j k * sigDiag 3 s f *
              e.connUp p.succ q.succ i.succ x * e.connUp 0 f j.succ x * e.connUp f r.succ k.succ x =
        2 * Tsp := by
      -- For `f = 0`, `connUp 0 0 = 0`; for `f = m.succ`, `m` must be `p` or `q` (since `m = r` gives `0`)
      have hrestrict_c0 : ∀ p q r : Fin 3,
          leviCivita3 p q r *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
              leviCivita3 i j k * sigDiag 3 s f *
                e.connUp p.succ q.succ i.succ x * e.connUp 0 f j.succ x * e.connUp f r.succ k.succ x =
          leviCivita3 p q r *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k *
                (e.connUp p.succ q.succ i.succ x * e.connUp 0 p.succ j.succ x * e.connUp p.succ r.succ k.succ x +
                 e.connUp p.succ q.succ i.succ x * e.connUp 0 q.succ j.succ x * e.connUp q.succ r.succ k.succ x) := by
        intro p q r
        by_cases hbij : Function.Bijective ![p, q, r]
        · refine congrArg (leviCivita3 p q r * ·) (Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
          rw [Fin.sum_univ_succ, hself 0 j.succ]; simp only [mul_zero, zero_mul, zero_add]
          have hperm := Fintype.sum_equiv (Equiv.ofBijective ![p, q, r] hbij)
            (fun l => leviCivita3 i j k * sigDiag 3 s (![p, q, r] l).succ *
              e.connUp p.succ q.succ i.succ x * e.connUp 0 (![p, q, r] l).succ j.succ x *
              e.connUp (![p, q, r] l).succ r.succ k.succ x)
            (fun m => leviCivita3 i j k * sigDiag 3 s m.succ *
              e.connUp p.succ q.succ i.succ x * e.connUp 0 m.succ j.succ x *
              e.connUp m.succ r.succ k.succ x)
            (fun _ => rfl)
          rw [← hperm, Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, sigDiag, Fin.cases_succ, mul_one,
            hself r.succ k.succ, mul_zero, add_zero]
          ring
        · have h0 : leviCivita3 p q r = 0 := by unfold leviCivita3; rw [dite_eq_right hbij]
          simp [h0]
      have hTsp_p : Tsp =
          ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k *
                e.connUp 0 p.succ i.succ x * e.connUp q.succ p.succ j.succ x *
                  e.connUp p.succ r.succ k.succ x := by
        dsimp only [Tsp]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => ?_
        by_cases hbij : Function.Bijective ![p, q, r]
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          have hperm := Fintype.sum_equiv (Equiv.ofBijective ![p, q, r] hbij)
            (fun l => leviCivita3 p q r * leviCivita3 i j k *
              e.connUp 0 p.succ i.succ x * e.connUp q.succ (![p, q, r] l).succ j.succ x *
              e.connUp (![p, q, r] l).succ r.succ k.succ x)
            (fun m => leviCivita3 p q r * leviCivita3 i j k *
              e.connUp 0 p.succ i.succ x * e.connUp q.succ m.succ j.succ x *
              e.connUp m.succ r.succ k.succ x)
            (fun _ => rfl)
          rw [← hperm, Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, hself q.succ j.succ, hself r.succ k.succ,
            mul_zero, zero_mul, add_zero]
          ring
        · have h0 : leviCivita3 p q r = 0 := by unfold leviCivita3; rw [dite_eq_right hbij]
          simp [h0]
      simp_rw [hrestrict_c0, mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      have h3a :
          ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k *
                (e.connUp p.succ q.succ i.succ x * e.connUp 0 p.succ j.succ x *
                  e.connUp p.succ r.succ k.succ x) = Tsp := by
        rw [hTsp_p]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => ?_
        refine congrArg (leviCivita3 p q r * ·) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [leviCivita3_swap01 i j k, hanti p.succ q.succ j.succ]; ring
      have h3b :
          ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k *
                (e.connUp p.succ q.succ i.succ x * e.connUp 0 q.succ j.succ x *
                  e.connUp q.succ r.succ k.succ x) = Tsp := by
        rw [hTsp_p, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => ?_
        rw [leviCivita3_swap01 p q r, neg_mul]
        rw [show (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k * (e.connUp q.succ p.succ i.succ x *
                e.connUp 0 p.succ j.succ x * e.connUp p.succ r.succ k.succ x)) =
            ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k * (e.connUp q.succ p.succ i.succ x *
                e.connUp 0 p.succ j.succ x * e.connUp p.succ r.succ k.succ x) from Finset.sum_comm]
        rw [← mul_neg]; refine congrArg (leviCivita3 p q r * ·) ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [leviCivita3_swap01 i j k]; ring
      rw [h3a, h3b]; ring
    -- `d = 0` term equals `-2 * Tsp` (swap `j ↔ k` and use antisymmetry)
    have h4 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
            leviCivita3 i j k * sigDiag 3 s f *
              e.connUp p.succ q.succ i.succ x * e.connUp r.succ f j.succ x * e.connUp f 0 k.succ x =
        -(2 * Tsp) := by
      rw [← h3, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_neg]; refine congrArg (leviCivita3 p q r * ·) ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun f _ => ?_
      rw [leviCivita3_swap12 i j k, hanti r.succ f k.succ, hanti f 0 j.succ]; ring
    rw [h1, h2, h3, h4]; ring
  -- Step 4: `gn.myersTransgression e x = 4 * D + (4 / 3) * T0 + 4 * Tsp`
  have hMyers : gn.myersTransgression e x = 4 * D + (4 / 3 : ℝ) * T0 + 4 * Tsp := by
    unfold myersTransgression
    have hcurv_exp : ∀ q r j k : Fin 3,
        sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x =
        (partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x +
          ∑ f : Fin 4, sigDiag 3 s f * e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x) -
        (partialDeriv k.succ (e.connUp q.succ r.succ j.succ) x +
          ∑ f : Fin 4, sigDiag 3 s f * e.connUp q.succ f k.succ x * e.connUp f r.succ j.succ x) := by
      intro q r j k
      rw [e.curvUp_eq hx he q.succ r.succ j.succ k.succ]
      have hsub : ∑ f : Fin 4, sigDiag 3 s f *
          (e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x -
           e.connUp q.succ f k.succ x * e.connUp f r.succ j.succ x) =
          (∑ f : Fin 4, sigDiag 3 s f * e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x) -
          (∑ f : Fin 4, sigDiag 3 s f * e.connUp q.succ f k.succ x * e.connUp f r.succ j.succ x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [hsub]; ring
    have hsub_jk : ∀ (i : Fin 3) (B : Fin 3 → Fin 3 → ℝ),
        ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * (B j k - B k j) =
        2 * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * B j k := by
      intro i B
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hsw : ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * B k j =
          - ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * B j k := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [leviCivita3_swap12 i j k]; ring
      rw [hsw]; ring
    have hinner : ∀ p q r i : Fin 3,
        ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            (sigDiag 3 s p.succ * e.connForm 0 p.succ i.succ x) *
            ((sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x) -
             (4 / 3 : ℝ) * sigDiag 3 s 0 *
               (sigDiag 3 s 0 * e.connForm q.succ 0 j.succ x) *
               (sigDiag 3 s r.succ * e.connForm 0 r.succ k.succ x)) =
        2 * (∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k *
              e.connUp 0 p.succ i.succ x * partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x) +
        (2 / 3 : ℝ) * (∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * s *
              e.connUp 0 p.succ i.succ x * e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x) +
        2 * (∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, leviCivita3 p q r * leviCivita3 i j k *
              e.connUp 0 p.succ i.succ x * e.connUp q.succ m.succ j.succ x *
                e.connUp m.succ r.succ k.succ x) := by
      intro p q r i
      let K : ℝ := leviCivita3 p q r * e.connUp 0 p.succ i.succ x
      let B : Fin 3 → Fin 3 → ℝ := fun j k =>
        partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x +
          ∑ f : Fin 4, sigDiag 3 s f * e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x
      have hstep : ∀ j k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            (sigDiag 3 s p.succ * e.connForm 0 p.succ i.succ x) *
            ((sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x) -
             (4 / 3 : ℝ) * sigDiag 3 s 0 *
               (sigDiag 3 s 0 * e.connForm q.succ 0 j.succ x) *
               (sigDiag 3 s r.succ * e.connForm 0 r.succ k.succ x)) =
          K * (leviCivita3 i j k * (B j k - B k j)) -
          (4 / 3 : ℝ) * (K * (leviCivita3 i j k * s *
            e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x)) := by
        intro j k
        rw [hcurv_exp q r j k]
        change leviCivita3 p q r * leviCivita3 i j k * e.connUp 0 p.succ i.succ x *
          ((B j k - B k j) - (4 / 3 : ℝ) * s * e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x) = _
        dsimp only [K]; ring
      simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsub_jk i B]
      have hBsplit :
          ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * B j k =
          (∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x) +
          (∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * s *
            e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x) +
          (∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, leviCivita3 i j k *
            e.connUp q.succ m.succ j.succ x * e.connUp m.succ r.succ k.succ x) := by
        have hBterm : ∀ j k : Fin 3, leviCivita3 i j k * B j k =
            leviCivita3 i j k * partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x +
            leviCivita3 i j k * s * e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x +
            ∑ m : Fin 3, leviCivita3 i j k * e.connUp q.succ m.succ j.succ x *
              e.connUp m.succ r.succ k.succ x := by
          intro j k
          dsimp only [B]
          rw [Fin.sum_univ_succ]
          simp only [sigDiag, Fin.cases_zero, Fin.cases_succ, one_mul]
          rw [mul_add, mul_add, Finset.mul_sum]
          have h1 : ∑ m : Fin 3, leviCivita3 i j k *
              (e.connUp q.succ m.succ j.succ x * e.connUp m.succ r.succ k.succ x) =
              ∑ m : Fin 3, leviCivita3 i j k *
                e.connUp q.succ m.succ j.succ x * e.connUp m.succ r.succ k.succ x :=
            Finset.sum_congr rfl fun m _ => by ring
          rw [h1]; ring
        simp_rw [hBterm, Finset.sum_add_distrib]
      rw [hBsplit]
      have hK1 : K * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k *
            partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x =
          ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k *
            e.connUp 0 p.succ i.succ x * partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [K]; ring
      have hK2 : K * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * s *
            e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x =
          ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * s *
            e.connUp 0 p.succ i.succ x * e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [K]; ring
      have hK3 : K * ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, leviCivita3 i j k *
            e.connUp q.succ m.succ j.succ x * e.connUp m.succ r.succ k.succ x =
          ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, leviCivita3 p q r * leviCivita3 i j k *
            e.connUp 0 p.succ i.succ x * e.connUp q.succ m.succ j.succ x *
              e.connUp m.succ r.succ k.succ x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by dsimp only [K]; ring
      have h2K : ∀ A : ℝ, K * (2 * A) = 2 * (K * A) := fun A => by ring
      simp only [mul_add, h2K, hK1, hK2, hK3]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [D, T0, Tsp]; ring
  rw [e.chernTransgression_eq_J1_add_J2 hx he 0, hJ1, hJ2, hMyers, hdivFlux]
  ring

/-- **Theorem 3a (Myers–Chern boundary density in Gaussian normal coordinates, general `s`)**:
for a `C^2` adapted orthonormal coframe `e` with `0 < (e.coframe x).det`, the Myers–Chern relative
transgression normal density equals:
`gn.myersTransgression e x = 8 * √|det h| * (det K + s * ∑ i j, Ĝ_{ij} K^{ij})`. -/
theorem myersTransgression_eq_myers {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2)
    (hpos : 0 < (e.coframe x).det) :
    gn.myersTransgression e x =
      8 * Real.sqrt |(gn.h x).det| *
        ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
          s * ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) := by
  have he1 : e.IsSmooth 1 := he.of_le (by norm_num)
  have hg2 : gn.toMetricField.IsSmooth 2 := e.metric_isSmooth he
  have hx_slice : Fin.tail x ∈ (gn.sliceMetric (x 0)).domain := gn.mem_sliceMetric_domain hx
  have hslice_smooth : (gn.sliceMetric (x 0)).IsSmooth 2 := gn.sliceMetric_isSmooth hg2 (x 0)
  let E : Matrix (Fin 3) (Fin 3) ℝ := gn.spatialCoframe e x
  let Km : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => gn.extCurvMixed i j x
  let EK : Matrix (Fin 3) (Fin 3) ℝ := E * Km
  have hEK : ∀ p i : Fin 3, EK p i = ∑ m : Fin 3, E p m * gn.extCurvMixed m i x :=
    fun p i => rfl
  let Rhat : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun a d j k =>
    ∑ b : Fin 3, gn.hInv x d b * (gn.sliceMetric (x 0)).riemann a b j k (Fin.tail x)
  -- Expand `myersTransgression` into intrinsic `\hat{R}` term and extrinsic `K^3` term
  have hstep :
      gn.myersTransgression e x =
      -2 * s * (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 p q r * leviCivita3 i j k * EK p i *
              (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k)) +
      (4 / 3 : ℝ) * (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 p q r * leviCivita3 i j k * EK p i * EK q j * EK r k) := by
    unfold myersTransgression
    have hinner : ∀ p q r i : Fin 3,
        ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            (sigDiag 3 s p.succ * e.connForm 0 p.succ i.succ x) *
            ((sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x) -
             (4 / 3 : ℝ) * sigDiag 3 s 0 *
               (sigDiag 3 s 0 * e.connForm q.succ 0 j.succ x) *
               (sigDiag 3 s r.succ * e.connForm 0 r.succ k.succ x)) =
        (-s) * (∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * EK p i *
          (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k)) +
        (2 / 3 : ℝ) * (∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k * EK p i * EK q j * EK r k) := by
      intro p q r i
      have hterm : ∀ j k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            (sigDiag 3 s p.succ * e.connForm 0 p.succ i.succ x) *
            ((sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x) -
             (4 / 3 : ℝ) * sigDiag 3 s 0 *
               (sigDiag 3 s 0 * e.connForm q.succ 0 j.succ x) *
               (sigDiag 3 s r.succ * e.connForm 0 r.succ k.succ x)) =
          (-s) * (leviCivita3 p q r * leviCivita3 i j k * EK p i *
            (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k)) +
          (-s * s) * (leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q k * EK r j)) +
          ((1 / 3 : ℝ) * (-s * s)) *
            (leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q j * EK r k)) := by
        intro j k
        have hw1 : sigDiag 3 s p.succ * e.connForm 0 p.succ i.succ x = -s * EK p i :=
          gn.adapted_connUp_0_succ_succ had hx p i
        have hw2 : sigDiag 3 s 0 * e.connForm q.succ 0 j.succ x = s * EK q j :=
          gn.adapted_connUp_succ_0_succ had hx he1 q j
        have hw3 : sigDiag 3 s r.succ * e.connForm 0 r.succ k.succ x = -s * EK r k :=
          gn.adapted_connUp_0_succ_succ had hx r k
        have hΩ : sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x =
            (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k) +
            s * (EK q k * EK r j - EK q j * EK r k) := by
          rw [gn.adapted_curvForm_succ_succ had hx he q r j k]
          refine congrArg (· + s * (EK q k * EK r j - EK q j * EK r k)) ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          dsimp only [Rhat, E, spatialCoframe]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [hw1, hw2, hw3, hΩ]
        simp only [sigDiag, Fin.cases_zero]
        have hs2 : s * s = 1 := gn.s_mul_s
        calc
          leviCivita3 p q r * leviCivita3 i j k * (-s * EK p i) *
              (((∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k) +
                s * (EK q k * EK r j - EK q j * EK r k)) -
                (4 / 3 : ℝ) * s * (s * EK q j) * (-s * EK r k))
            = (-s) * (leviCivita3 p q r * leviCivita3 i j k * EK p i *
                (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k)) +
              (-s * s) * (leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q k * EK r j)) +
              (s * s - (4 / 3 : ℝ) * (s * s) * (s * s)) *
                (leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q j * EK r k)) := by ring
          _ = _ := by
                have hnss : -s * s = -1 := by linarith [hs2]
                rw [hs2, hnss]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap :
          ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q k * EK r j) =
          - ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q j * EK r k) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [leviCivita3_swap12 i j k]; ring
      have hneg_ss : -s * s = -1 := by linarith [gn.s_mul_s]
      rw [hswap, hneg_ss]
      have hassoc :
          ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q j * EK r k) =
          ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * EK p i * EK q j * EK r k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hassoc]; ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- Term 2 (extrinsic `K^3` term): equals `8 * E.det * Km.det`
  have hK3 :
      (4 / 3 : ℝ) * (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k * EK p i * EK q j * EK r k) =
      8 * E.det * Km.det := by
    have hinner : ∀ p q r : Fin 3,
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k * EK p i * EK q j * EK r k =
        leviCivita3 p q r * leviCivita3 p q r * EK.det := by
      intro p q r
      rw [mul_assoc, ← sum_leviCivita3_matrix_mul EK p q r]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hinner, ← Finset.sum_mul, sum_leviCivita3_sq]
    dsimp only [EK]
    rw [Matrix.det_mul]; ring
  -- Term 1 (intrinsic `\hat{R}` term): equals `8 * s * E.det * ∑ i j, Ĝ_{ij} K^{ij}`
  have hIntr :
      -2 * s * (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k * EK p i *
            (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k)) =
      8 * s * E.det * ∑ i : Fin 3, ∑ j : Fin 3,
        (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
          (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x) := by
    -- Contract `p, q, r` with `E` via `sum_leviCivita3_matrix_mul Eᵀ`
    have hpullE :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 p q r * leviCivita3 i j k * EK p i *
              (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k) =
        E.det * ∑ m : Fin 3, ∑ a : Fin 3, ∑ d : Fin 3,
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 m a d * leviCivita3 i j k * gn.extCurvMixed m i x * Rhat a d j k := by
      -- Move `m, a, d, i, j, k` outside `p, q, r`
      have h1 :
          ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 p q r * leviCivita3 i j k * EK p i *
                (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k) =
          ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
            ∑ m : Fin 3, ∑ a : Fin 3, ∑ d : Fin 3,
              (leviCivita3 p q r * Eᵀ m p * Eᵀ a q * Eᵀ d r) *
                (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
                  leviCivita3 i j k * gn.extCurvMixed m i x * Rhat a d j k) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => ?_
        have hstep1 : ∀ i j k : Fin 3,
            leviCivita3 p q r * leviCivita3 i j k * EK p i *
              (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k) =
            ∑ m : Fin 3, ∑ a : Fin 3, ∑ d : Fin 3,
              (leviCivita3 p q r * Eᵀ m p * Eᵀ a q * Eᵀ d r) *
                (leviCivita3 i j k * gn.extCurvMixed m i x * Rhat a d j k) := by
          intro i j k
          rw [hEK p i]
          have hm : leviCivita3 p q r * leviCivita3 i j k * (∑ m : Fin 3, E p m * gn.extCurvMixed m i x) =
              ∑ m : Fin 3, leviCivita3 p q r * leviCivita3 i j k * (E p m * gn.extCurvMixed m i x) :=
            Finset.mul_sum _ _ _
          rw [hm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by
            simp only [Matrix.transpose_apply]; ring
        simp_rw [hstep1]
        have hcomm33 : ∀ F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
            (∑ i, ∑ j, ∑ k, ∑ m, ∑ a, ∑ d, F i j k m a d) =
            ∑ m, ∑ a, ∑ d, ∑ i, ∑ j, ∑ k, F i j k m a d := by
          intro F
          have h31 : ∀ G : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
              (∑ i, ∑ j, ∑ k, ∑ x, G i j k x) = ∑ x, ∑ i, ∑ j, ∑ k, G i j k x := by
            intro G
            trans (∑ i, ∑ j, ∑ x, ∑ k, G i j k x)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            trans (∑ i, ∑ x, ∑ j, ∑ k, G i j k x)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            exact Finset.sum_comm
          rw [h31 (fun i j k m => ∑ a, ∑ d, F i j k m a d)]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [h31 (fun i j k a => ∑ d, F i j k m a d)]
          refine Finset.sum_congr rfl fun a _ => h31 (fun i j k d => F i j k m a d)
        rw [hcomm33]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
      rw [h1]
      have hcomm33' : ∀ F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
          (∑ p, ∑ q, ∑ r, ∑ m, ∑ a, ∑ d, F p q r m a d) =
          ∑ m, ∑ a, ∑ d, ∑ p, ∑ q, ∑ r, F p q r m a d := by
        intro F
        have h31 : ∀ G : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
            (∑ p, ∑ q, ∑ r, ∑ x, G p q r x) = ∑ x, ∑ p, ∑ q, ∑ r, G p q r x := by
          intro G
          trans (∑ p, ∑ q, ∑ x, ∑ r, G p q r x)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          trans (∑ p, ∑ x, ∑ q, ∑ r, G p q r x)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          exact Finset.sum_comm
        rw [h31 (fun p q r m => ∑ a, ∑ d, F p q r m a d)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [h31 (fun p q r a => ∑ d, F p q r m a d)]
        refine Finset.sum_congr rfl fun a _ => h31 (fun p q r d => F p q r m a d)
      rw [hcomm33']
      simp_rw [← Finset.sum_mul, sum_leviCivita3_matrix_mul Eᵀ, Matrix.det_transpose]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_comm (leviCivita3 m a d) E.det, mul_assoc]
      refine congrArg (E.det * ·) ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    -- Antisymmetry of `Rhat a d j k`
    have hRhat1 : ∀ a d j k : Fin 3, Rhat d a j k = -Rhat a d j k := by
      intro a d j k
      dsimp only [Rhat]
      have hinv_eq : ∀ u v : Fin 3, (gn.sliceMetric (x 0)).inv (Fin.tail x) u v = gn.hInv x u v := by
        intro u v; rw [gn.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]
      have hlow : ∀ u v : Fin 3,
          ∑ b : Fin 3, gn.hInv x v b * (gn.sliceMetric (x 0)).riemann u b j k (Fin.tail x) =
          ∑ b : Fin 3, ∑ l : Fin 3, gn.hInv x u l * gn.hInv x v b *
            (gn.sliceMetric (x 0)).riemannLower l b j k (Fin.tail x) := by
        intro u v
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← (gn.sliceMetric (x 0)).sum_inv_mul_riemannLower hx_slice u b j k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [hinv_eq u l]; ring
      rw [hlow d a, hlow a d, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [(gn.sliceMetric (x 0)).riemannLower_antisymm_first hx_slice hslice_smooth b l j k]; ring
    have hRhat2 : ∀ a d j k : Fin 3, Rhat a d k j = -Rhat a d j k := by
      intro a d j k
      dsimp only [Rhat]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [(gn.sliceMetric (x 0)).riemann_antisymm_last a b j k (Fin.tail x)]; ring
    -- Contractions of `Rhat` to slice Ricci and scalar curvature
    have hRhat_ricci : ∀ i a : Fin 3,
        ∑ d : Fin 3, Rhat i d a d =
        ∑ l : Fin 3, gn.hInv x i l * (gn.sliceMetric (x 0)).ricci l a (Fin.tail x) := by
      intro i a
      dsimp only [Rhat]
      have hinv_eq : ∀ u v : Fin 3, (gn.sliceMetric (x 0)).inv (Fin.tail x) u v = gn.hInv x u v := by
        intro u v; rw [gn.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]
      have hstep : ∀ d b : Fin 3,
          gn.hInv x d b * (gn.sliceMetric (x 0)).riemann i b a d (Fin.tail x) =
          ∑ l : Fin 3, gn.hInv x i l *
            (gn.hInv x d b * (gn.sliceMetric (x 0)).riemannLower d a b l (Fin.tail x)) := by
        intro d b
        rw [← (gn.sliceMetric (x 0)).sum_inv_mul_riemannLower hx_slice i b a d, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hinv_eq i l]
        have hsym : (gn.sliceMetric (x 0)).riemannLower l b a d (Fin.tail x) =
            (gn.sliceMetric (x 0)).riemannLower d a b l (Fin.tail x) := by
          rw [(gn.sliceMetric (x 0)).riemannLower_antisymm_last l b a d (Fin.tail x),
              (gn.sliceMetric (x 0)).riemannLower_pair_symm hx_slice hslice_smooth l b d a,
              (gn.sliceMetric (x 0)).riemannLower_antisymm_last d a l b (Fin.tail x)]
          ring
        rw [hsym]; ring
      simp_rw [hstep]
      trans (∑ d : Fin 3, ∑ l : Fin 3, ∑ b : Fin 3,
          gn.hInv x i l * (gn.hInv x d b * (gn.sliceMetric (x 0)).riemannLower d a b l (Fin.tail x)))
      · exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(gn.sliceMetric (x 0)).ricci_symm hx_slice hslice_smooth l a]
      unfold MetricField.ricci
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
      refine congrArg (gn.hInv x i l * ·) ?_
      rw [← (gn.sliceMetric (x 0)).sum_inv_mul_riemannLower hx_slice b a b l]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hinv_eq b d, gn.hInv_symm_apply hx b d]
    have hRhat_scalar :
        ∑ a : Fin 3, ∑ d : Fin 3, Rhat a d a d =
        (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) := by
      simp_rw [hRhat_ricci]
      unfold MetricField.scalarCurvature
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      rw [gn.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail,
          (gn.sliceMetric (x 0)).ricci_symm hx_slice hslice_smooth i l]
    rw [hpullE, sum_leviCivita3_double_contract (fun m i => gn.extCurvMixed m i x) Rhat hRhat1 hRhat2]
    simp_rw [hRhat_scalar]
    have hRicTerm :
        ∑ a : Fin 3, ∑ i : Fin 3, ∑ d : Fin 3, gn.extCurvMixed a i x * Rhat i d a d =
        ∑ a : Fin 3, ∑ l : Fin 3, (gn.sliceMetric (x 0)).ricci l a (Fin.tail x) *
          (∑ i : Fin 3, gn.hInv x l i * gn.extCurvMixed a i x) := by
      have h1 : ∀ a i : Fin 3,
          ∑ d : Fin 3, gn.extCurvMixed a i x * Rhat i d a d =
          ∑ l : Fin 3, gn.extCurvMixed a i x * gn.hInv x i l *
            (gn.sliceMetric (x 0)).ricci l a (Fin.tail x) := by
        intro a i
        rw [← Finset.mul_sum, hRhat_ricci i a, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      simp_rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [gn.hInv_symm_apply hx i l]; ring
    rw [hRicTerm]
    have hEin :
        ∑ i : Fin 3, ∑ j : Fin 3,
          (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
            (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x) =
        (∑ j : Fin 3, ∑ i : Fin 3, (gn.sliceMetric (x 0)).ricci i j (Fin.tail x) *
          (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) -
        (1 / 2 : ℝ) * (∑ a : Fin 3, gn.extCurvMixed a a x) *
          (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) := by
      unfold MetricField.einstein
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      refine congrArg₂ (· - ·) Finset.sum_comm ?_
      have htr :
          ∑ i : Fin 3, ∑ j : Fin 3,
            (1 / 2 : ℝ) * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) *
              (gn.sliceMetric (x 0)).val (Fin.tail x) i j *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x) =
          (1 / 2 : ℝ) * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) *
            ∑ j : Fin 3, ∑ k : Fin 3,
              (∑ i : Fin 3, gn.h x j i * gn.hInv x i k) * gn.extCurvMixed j k x := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        have hstep : ∀ i : Fin 3,
            (1 / 2 : ℝ) * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) *
              (gn.sliceMetric (x 0)).val (Fin.tail x) i j *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x) =
            ∑ k : Fin 3, (1 / 2 : ℝ) * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) *
              ((gn.h x j i * gn.hInv x i k) * gn.extCurvMixed j k x) := by
          intro i
          have hval : (gn.sliceMetric (x 0)).val (Fin.tail x) i j = gn.h x j i := by
            change gn.h (Fin.cons (x 0) (Fin.tail x)) i j = gn.h x j i
            rw [Fin.cons_self_tail, gn.h_symm_apply hx i j]
          rw [hval, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
      rw [htr]
      simp_rw [gn.sum_h_mul_hInv hx]
      have hdiag : ∑ j : Fin 3, ∑ k : Fin 3,
          (if j = k then (1 : ℝ) else 0) * gn.extCurvMixed j k x =
          ∑ a : Fin 3, gn.extCurvMixed a a x := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk])
          (fun h => absurd (Finset.mem_univ j) h)]
        simp
      rw [hdiag]; ring
    rw [hEin]; ring
  rw [hstep, hK3, hIntr]
  have hdet : E.det = Real.sqrt |(gn.h x).det| := by
    rw [← gn.adapted_det_eq_spatial_det had hx, gn.adapted_det_eq_sqrt_h hx hpos]
  rw [hdet]; ring

/-- **Theorem 3b (Normal-signed Myers–Chern boundary density, general `s`)**:
multiplying `gn.myersTransgression e x` by `s` (`g_{00} = s`) yields
`8 * √|det h| * (s * det K + ∑ i j, Ĝ_{ij} K^{ij})`. -/
theorem s_mul_myersTransgression_eq_myers {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2)
    (hpos : 0 < (e.coframe x).det) :
    s * gn.myersTransgression e x =
      8 * Real.sqrt |(gn.h x).det| *
        (s * (Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
          ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) := by
  rw [gn.myersTransgression_eq_myers had hx he hpos]
  have hs2 : s * s = 1 := gn.s_mul_s
  calc
    s * (8 * Real.sqrt |(gn.h x).det| *
      ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
        s * ∑ i : Fin 3, ∑ j : Fin 3,
          (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
            (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)))
      = 8 * Real.sqrt |(gn.h x).det| *
          (s * (Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
            (s * s) * ∑ i : Fin 3, ∑ j : Fin 3,
              (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
                (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) := by ring
    _ = _ := by rw [hs2, one_mul]

/-- **Theorem 3 (Gaussian-normal Chern transgression boundary term, general `s`)**:
for a `C^2` adapted orthonormal coframe `e` with `0 < (e.coframe x).det`, the normal component
`e.chernTransgression x 0` equals the Myers–Chern boundary density
`8 * √|det h| * (det K + s * ∑ i j, Ĝ_{ij} K^{ij})` plus the spatial divergence
`∑ j, ∂_{j+1} (gn.myersSpatialFlux e · j) x`. -/
theorem chernTransgression_zero_eq_myers {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2)
    (hpos : 0 < (e.coframe x).det) :
    e.chernTransgression x 0 =
      8 * Real.sqrt |(gn.h x).det| *
        ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
          s * ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) +
        ∑ j : Fin 3, partialDeriv j.succ (fun y => gn.myersSpatialFlux e y j) x := by
  rw [gn.chernTransgression_zero_eq_myersTransgression_add_div e hx he,
      gn.myersTransgression_eq_myers had hx he hpos]

/-- **Riemannian (`s = +1`) Myers–Chern boundary density**:
`gn.myersTransgression e x = 8 * √|det h| * (det K + ∑ i j, Ĝ_{ij} K^{ij})`.
On the unit 3-sphere `S^3 = ∂B^4` (`K = I`, `Ĝ = -h`, `Ĝ_{ij} K^{ij} = -3`), this evaluates to
`8 * (1 - 3) = -16`, integrating over `S^3` (volume `2π²`) to `-32π² = -32π² χ(B^4)`. -/
theorem myersTransgression_eq_myers_riemannian (gn : GaussianNormalMetric 3 1)
    {e : OrthonormalCoframe 3 gn.toMetricField 1} (had : gn.IsAdaptedCoframe e)
    {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2) (hpos : 0 < (e.coframe x).det) :
    gn.myersTransgression e x =
      8 * Real.sqrt |(gn.h x).det| *
        ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
          ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) := by
  simpa using gn.myersTransgression_eq_myers had hx he hpos

/-- **Lorentzian (`s = -1`) Myers–Chern boundary density**:
`gn.myersTransgression e x = 8 * √|det h| * (det K - ∑ i j, Ĝ_{ij} K^{ij})`
(equivalently `-gn.myersTransgression e x = -8 * √|det h| * (det K - ∑ i j, Ĝ_{ij} K^{ij})`). -/
theorem myersTransgression_eq_myers_lorentzian (gn : GaussianNormalMetric 3 (-1))
    {e : OrthonormalCoframe 3 gn.toMetricField (-1)} (had : gn.IsAdaptedCoframe e)
    {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2) (hpos : 0 < (e.coframe x).det) :
    gn.myersTransgression e x =
      8 * Real.sqrt |(gn.h x).det| *
        ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det -
          ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) := by
  rw [gn.myersTransgression_eq_myers had hx he hpos]; ring

/-- **Riemannian (`s = +1`) normal Chern transgression identity**:
`e.chernTransgression x 0 = 8 * √|det h| * (det K + ∑ i j, Ĝ_{ij} K^{ij}) + div_spatial(F)`. -/
theorem chernTransgression_zero_eq_myers_riemannian (gn : GaussianNormalMetric 3 1)
    {e : OrthonormalCoframe 3 gn.toMetricField 1} (had : gn.IsAdaptedCoframe e)
    {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2) (hpos : 0 < (e.coframe x).det) :
    e.chernTransgression x 0 =
      8 * Real.sqrt |(gn.h x).det| *
        ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
          ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) +
        ∑ j : Fin 3, partialDeriv j.succ (fun y => gn.myersSpatialFlux e y j) x := by
  simpa using gn.chernTransgression_zero_eq_myers had hx he hpos

/-- **Lorentzian (`s = -1`) normal Chern transgression identity**:
`e.chernTransgression x 0 = 8 * √|det h| * (det K - ∑ i j, Ĝ_{ij} K^{ij}) + div_spatial(F)`. -/
theorem chernTransgression_zero_eq_myers_lorentzian (gn : GaussianNormalMetric 3 (-1))
    {e : OrthonormalCoframe 3 gn.toMetricField (-1)} (had : gn.IsAdaptedCoframe e)
    {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2) (hpos : 0 < (e.coframe x).det) :
    e.chernTransgression x 0 =
      8 * Real.sqrt |(gn.h x).det| *
        ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det -
          ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) +
        ∑ j : Fin 3, partialDeriv j.succ (fun y => gn.myersSpatialFlux e y j) x := by
  rw [gn.chernTransgression_zero_eq_myers had hx he hpos]; ring

end GaussianNormalMetric

end PseudoRiemannian
