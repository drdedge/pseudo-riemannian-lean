import PseudoRiemannian.Solutions.KerrSpecification

/-!
# Separation of the Kerr geodesic equations (pointwise identities)

For a tangent vector `u` at a point `x` of the Boyer–Lindquist chart `kerrDomain M a`, let
* `E = -g(∂_t, u)`, `L = g(∂_φ, u)`, `μ² = -g(u, u)`,
* `𝒦 = K(u, u)` with Carter's tensor `K = r² g + Δ w₀ ⊗ w₀ - (Σ²/Δ) dr ⊗ dr`,
  `w₀ = dt - a sin²θ dφ` (`kerrCarterMatrix`).

We prove the exact first-order (Hamilton–Jacobi separated) form of the Kerr geodesic equations as
algebraic identities, valid for *every* vector `u` (no field equation, no ODE):

* `kerr_radial_separation`: `Σ² (u^r)² = R(r) = ((r² + a²)E - aL)² - Δ (𝒦 + μ² r²)`;
* `kerr_polar_separation`: `Σ² (u^θ)² = Θ(θ) = 𝒦 - μ² a² cos²θ - (a E sinθ - L / sinθ)²`;
* `kerr_phi_separation`, `kerr_t_separation`: the `φ` and `t` first-order equations.

Combined with the conservation of `E`, `L`, `μ²` (Killing vectors, affine parametrisation) and of
`𝒦` (Carter's Killing tensor), these give the separated radial/polar equations along geodesics.

Finally `kerrRadialPotential` is the normalised photon radial potential
`R(r) = (r² + a² - aξ)² - Δ (η + (ξ - a)²)` (`E = 1`, `ξ = L`, `η = Q`); `bardeen_critical`
shows that Bardeen's critical parameters `ξ_c(r), η_c(r)` solve `R = R' = 0` (the double-root
locus; existence of the spherical orbits and the shadow projection are not formalised).
-/

namespace PseudoRiemannian

/-- The quadratic form `∑ a b, A a b u^a u^b` of a `4 × 4` matrix. -/
def quadForm4 (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, A a b * u a * u b

/-- Carter's Killing tensor of Kerr in Boyer–Lindquist coordinates (lower indices):
`K = r² g + Δ (dt - a sin²θ dφ)² - (Σ²/Δ) dr²`. -/
noncomputable def kerrCarterMatrix (M a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let s := Real.sin (x 2) ^ 2
  let S := kerrSigma a r (x 2)
  let D := kerrDelta M a r
  (r ^ 2) • kerrBoyerLindquistMatrix M a x +
    !![D,         0,          0, -D * a * s;
       0,         -S ^ 2 / D, 0, 0;
       0,         0,          0, 0;
       -D * a * s, 0,         0, D * a ^ 2 * s ^ 2]

/-- Conserved energy `E = -g(∂_t, u)` for the Boyer–Lindquist metric. -/
noncomputable def kerrEnergy (M a : ℝ) (x u : Fin 4 → ℝ) : ℝ :=
  -∑ b : Fin 4, kerrBoyerLindquistMatrix M a x 0 b * u b

/-- Conserved axial angular momentum `L = g(∂_φ, u)`. -/
noncomputable def kerrAngMom (M a : ℝ) (x u : Fin 4 → ℝ) : ℝ :=
  ∑ b : Fin 4, kerrBoyerLindquistMatrix M a x 3 b * u b

/-- Rest-mass squared `μ² = -g(u, u)`. -/
noncomputable def kerrMassSq (M a : ℝ) (x u : Fin 4 → ℝ) : ℝ :=
  -quadForm4 (kerrBoyerLindquistMatrix M a x) u

/-- The Carter quantity `𝒦 = K(u, u)`. -/
noncomputable def kerrCarterQuad (M a : ℝ) (x u : Fin 4 → ℝ) : ℝ :=
  quadForm4 (kerrCarterMatrix M a x) u

section Algebra

/-- Expand a quadratic form of an explicit `4 × 4` matrix. -/
private theorem quadForm4_expand (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) :
    quadForm4 A u =
      A 0 0 * u 0 * u 0 + A 0 1 * u 0 * u 1 + A 0 2 * u 0 * u 2 + A 0 3 * u 0 * u 3 +
      (A 1 0 * u 1 * u 0 + A 1 1 * u 1 * u 1 + A 1 2 * u 1 * u 2 + A 1 3 * u 1 * u 3) +
      (A 2 0 * u 2 * u 0 + A 2 1 * u 2 * u 1 + A 2 2 * u 2 * u 2 + A 2 3 * u 2 * u 3) +
      (A 3 0 * u 3 * u 0 + A 3 1 * u 3 * u 1 + A 3 2 * u 3 * u 2 + A 3 3 * u 3 * u 3) := by
  simp only [quadForm4, Fin.sum_univ_four]

end Algebra

section Separation

variable {M a : ℝ} {x : Fin 4 → ℝ}

/-- Explicit `E`, `L`, `μ²`, `𝒦` in Boyer–Lindquist components, with `sin²θ` written as `s`
and `cos²θ` as `1 - s`. -/
private theorem kerr_quantities_explicit (u : Fin 4 → ℝ) :
    let r := x 1
    let s := Real.sin (x 2) ^ 2
    let S := r ^ 2 + a ^ 2 * (1 - s)
    let D := r ^ 2 - 2 * M * r + a ^ 2
    kerrEnergy M a x u = (1 - 2 * M * r / S) * u 0 + 2 * M * a * r * s / S * u 3 ∧
    kerrAngMom M a x u = -2 * M * a * r * s / S * u 0 +
      ((r ^ 2 + a ^ 2) ^ 2 - D * a ^ 2 * s) * s / S * u 3 ∧
    kerrMassSq M a x u = -(-(1 - 2 * M * r / S) * u 0 ^ 2 + 2 * (-2 * M * a * r * s / S) * u 0 * u 3 +
      S / D * u 1 ^ 2 + S * u 2 ^ 2 + ((r ^ 2 + a ^ 2) ^ 2 - D * a ^ 2 * s) * s / S * u 3 ^ 2) ∧
    kerrCarterQuad M a x u = r ^ 2 * (-(1 - 2 * M * r / S) * u 0 ^ 2 +
        2 * (-2 * M * a * r * s / S) * u 0 * u 3 + S / D * u 1 ^ 2 + S * u 2 ^ 2 +
        ((r ^ 2 + a ^ 2) ^ 2 - D * a ^ 2 * s) * s / S * u 3 ^ 2) +
      D * (u 0 - a * s * u 3) ^ 2 - S ^ 2 / D * u 1 ^ 2 := by
  intro r s S D
  have hc : Real.cos (x 2) ^ 2 = 1 - s := by
    have := Real.sin_sq_add_cos_sq (x 2); simp only [s]; linarith
  have hS : kerrSigma a (x 1) (x 2) = S := by simp only [kerrSigma, hc, S, r]
  have hD : kerrDelta M a (x 1) = D := by simp only [kerrDelta, D, r]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [kerrEnergy, Fin.sum_univ_four, kerrBoyerLindquistMatrix, hS, hD]
    simp
    ring
  · simp only [kerrAngMom, Fin.sum_univ_four, kerrBoyerLindquistMatrix, hS, hD]
    simp
    ring
  · simp only [kerrMassSq, quadForm4_expand, kerrBoyerLindquistMatrix, hS, hD]
    simp
    ring
  · simp only [kerrCarterQuad, quadForm4_expand, kerrCarterMatrix, kerrBoyerLindquistMatrix,
      hS, hD]
    simp
    ring

/-- Positivity data on `kerrDomain`, in the `s = sin²θ` variables. -/
private theorem kerr_domain_facts (hx : x ∈ kerrDomain M a) :
    0 < (x 1) ^ 2 + a ^ 2 * (1 - Real.sin (x 2) ^ 2) ∧
    0 < (x 1) ^ 2 - 2 * M * (x 1) + a ^ 2 ∧ Real.sin (x 2) ^ 2 ≠ 0 := by
  have hc : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (x 2); linarith
  refine ⟨?_, ?_, pow_ne_zero 2 hx.2.2⟩
  · have := hx.1; simp only [kerrSigma, hc] at this; exact this
  · exact hx.2.1

/-- **Radial separation.** For every tangent vector `u` at a point of the Kerr chart,
`Σ² (u^r)² = ((r² + a²) E - a L)² - Δ (𝒦 + μ² r²)`. -/
theorem kerr_radial_separation (hx : x ∈ kerrDomain M a) (u : Fin 4 → ℝ) :
    kerrSigma a (x 1) (x 2) ^ 2 * u 1 ^ 2 =
      (((x 1) ^ 2 + a ^ 2) * kerrEnergy M a x u - a * kerrAngMom M a x u) ^ 2 -
        kerrDelta M a (x 1) * (kerrCarterQuad M a x u + kerrMassSq M a x u * (x 1) ^ 2) := by
  obtain ⟨hE, hL, hm, hK⟩ := kerr_quantities_explicit (M := M) (a := a) (x := x) u
  obtain ⟨hS, hD, hs⟩ := kerr_domain_facts hx
  have hS' := hS.ne'
  have hD' := hD.ne'
  have hs1 : Real.sin (x 2) ≠ 0 := hx.2.2
  have hc : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (x 2); linarith
  rw [hE, hL, hm, hK]
  simp only [kerrSigma, kerrDelta, hc]
  set S := x 1 ^ 2 + a ^ 2 * (1 - Real.sin (x 2) ^ 2) with hSd
  set D := x 1 ^ 2 - 2 * M * x 1 + a ^ 2 with hDd
  field_simp
  rw [hSd, hDd]
  ring

/-- **Polar separation.** For every tangent vector `u` at a point of the Kerr chart,
`Σ² (u^θ)² = 𝒦 - μ² a² cos²θ - (a E sinθ - L / sinθ)²`, written without odd powers of `sinθ` as
`𝒦 - μ² a² cos²θ - (a² E² sin²θ - 2 a E L + L² / sin²θ)`. -/
theorem kerr_polar_separation (hx : x ∈ kerrDomain M a) (u : Fin 4 → ℝ) :
    kerrSigma a (x 1) (x 2) ^ 2 * u 2 ^ 2 =
      kerrCarterQuad M a x u - kerrMassSq M a x u * a ^ 2 * Real.cos (x 2) ^ 2 -
        (a ^ 2 * kerrEnergy M a x u ^ 2 * Real.sin (x 2) ^ 2 -
          2 * a * kerrEnergy M a x u * kerrAngMom M a x u +
          kerrAngMom M a x u ^ 2 / Real.sin (x 2) ^ 2) := by
  obtain ⟨hE, hL, hm, hK⟩ := kerr_quantities_explicit (M := M) (a := a) (x := x) u
  obtain ⟨hS, hD, hs⟩ := kerr_domain_facts hx
  have hS' := hS.ne'
  have hD' := hD.ne'
  have hs1 : Real.sin (x 2) ≠ 0 := hx.2.2
  have hc : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (x 2); linarith
  rw [hE, hL, hm, hK]
  simp only [kerrSigma, hc]
  set S := x 1 ^ 2 + a ^ 2 * (1 - Real.sin (x 2) ^ 2) with hSd
  set D := x 1 ^ 2 - 2 * M * x 1 + a ^ 2 with hDd
  field_simp
  rw [hSd, hDd]
  ring

/-- **Positivity of the Carter quantity.** Whenever `μ² = -g(u, u) ≥ 0` (`u` timelike or null),
the Carter quantity is non-negative:
`𝒦 = Σ² (u^θ)² + μ² a² cos²θ + (a E sinθ - L / sinθ)² ≥ 0`. -/
theorem kerrCarterQuad_nonneg (hx : x ∈ kerrDomain M a) (u : Fin 4 → ℝ)
    (hμ : 0 ≤ kerrMassSq M a x u) : 0 ≤ kerrCarterQuad M a x u := by
  have hpol := kerr_polar_separation hx u
  have hs1 : Real.sin (x 2) ≠ 0 := hx.2.2
  have hsq : a ^ 2 * kerrEnergy M a x u ^ 2 * Real.sin (x 2) ^ 2 -
      2 * a * kerrEnergy M a x u * kerrAngMom M a x u +
      kerrAngMom M a x u ^ 2 / Real.sin (x 2) ^ 2 =
      (a * kerrEnergy M a x u * Real.sin (x 2) - kerrAngMom M a x u / Real.sin (x 2)) ^ 2 := by
    field_simp
    ring
  have h1 : 0 ≤ kerrSigma a (x 1) (x 2) ^ 2 * u 2 ^ 2 := by positivity
  have h2 : 0 ≤ kerrMassSq M a x u * a ^ 2 * Real.cos (x 2) ^ 2 := by positivity
  have h3 : 0 ≤ (a * kerrEnergy M a x u * Real.sin (x 2) -
      kerrAngMom M a x u / Real.sin (x 2)) ^ 2 := sq_nonneg _
  rw [hsq] at hpol
  linarith

/-- **Azimuthal equation.** `Σ u^φ = (a/Δ) ((r² + a²) E - a L) - (a E - L / sin²θ)`. -/
theorem kerr_phi_separation (hx : x ∈ kerrDomain M a) (u : Fin 4 → ℝ) :
    kerrSigma a (x 1) (x 2) * u 3 =
      a / kerrDelta M a (x 1) *
          (((x 1) ^ 2 + a ^ 2) * kerrEnergy M a x u - a * kerrAngMom M a x u) -
        (a * kerrEnergy M a x u - kerrAngMom M a x u / Real.sin (x 2) ^ 2) := by
  obtain ⟨hE, hL, -, -⟩ := kerr_quantities_explicit (M := M) (a := a) (x := x) u
  obtain ⟨hS, hD, hs⟩ := kerr_domain_facts hx
  have hS' := hS.ne'
  have hD' := hD.ne'
  have hs1 : Real.sin (x 2) ≠ 0 := hx.2.2
  have hc : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (x 2); linarith
  rw [hE, hL]
  simp only [kerrSigma, kerrDelta, hc]
  set S := x 1 ^ 2 + a ^ 2 * (1 - Real.sin (x 2) ^ 2) with hSd
  set D := x 1 ^ 2 - 2 * M * x 1 + a ^ 2 with hDd
  field_simp
  rw [hSd, hDd]
  ring

/-- **Time equation.** `Σ u^t = ((r² + a²)/Δ) ((r² + a²) E - a L) - a (a E sin²θ - L)`. -/
theorem kerr_t_separation (hx : x ∈ kerrDomain M a) (u : Fin 4 → ℝ) :
    kerrSigma a (x 1) (x 2) * u 0 =
      ((x 1) ^ 2 + a ^ 2) / kerrDelta M a (x 1) *
          (((x 1) ^ 2 + a ^ 2) * kerrEnergy M a x u - a * kerrAngMom M a x u) -
        a * (a * kerrEnergy M a x u * Real.sin (x 2) ^ 2 - kerrAngMom M a x u) := by
  obtain ⟨hE, hL, -, -⟩ := kerr_quantities_explicit (M := M) (a := a) (x := x) u
  obtain ⟨hS, hD, hs⟩ := kerr_domain_facts hx
  have hS' := hS.ne'
  have hD' := hD.ne'
  have hs1 : Real.sin (x 2) ≠ 0 := hx.2.2
  have hc : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (x 2); linarith
  rw [hE, hL]
  simp only [kerrSigma, kerrDelta, hc]
  set S := x 1 ^ 2 + a ^ 2 * (1 - Real.sin (x 2) ^ 2) with hSd
  set D := x 1 ^ 2 - 2 * M * x 1 + a ^ 2 with hDd
  field_simp
  rw [hSd, hDd]
  ring

/-- **Schwarzschild limit.** At `a = 0` the Carter quantity is the total angular momentum squared:
`𝒦 = r⁴ ((u^θ)² + sin²θ (u^φ)²)`. -/
theorem kerrCarterQuad_zero_spin (hx : x ∈ kerrDomain M 0) (u : Fin 4 → ℝ) :
    kerrCarterQuad M 0 x u = (x 1) ^ 4 * (u 2 ^ 2 + Real.sin (x 2) ^ 2 * u 3 ^ 2) := by
  obtain ⟨-, -, -, hK⟩ := kerr_quantities_explicit (M := M) (a := 0) (x := x) u
  obtain ⟨hS, hD, hs⟩ := kerr_domain_facts hx
  have hS' := hS.ne'
  have hD' := hD.ne'
  have hs1 : Real.sin (x 2) ≠ 0 := hx.2.2
  rw [hK]
  have hr : (x 1) ^ 2 + 0 ^ 2 * (1 - Real.sin (x 2) ^ 2) ≠ 0 := ne_of_gt hS
  field_simp
  ring

end Separation

section Independence

variable {M a : ℝ} {x : Fin 4 → ℝ}

/-- Partial derivative (in the vector argument) of a quadratic form:
`∂_μ (A u u) = ∑ b, (A μ b + A b μ) u^b`. -/
theorem partialDeriv_quadForm4 (A : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) (u : Fin 4 → ℝ) :
    partialDeriv μ (quadForm4 A) u = ∑ b : Fin 4, (A μ b + A b μ) * u b := by
  have hlin : ∀ i : Fin 4, HasFDerivAt (fun v : Fin 4 → ℝ => v i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) u :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (fun v : Fin 4 → ℝ => v i) u :=
    fun i => (hlin i).differentiableAt
  have hpd : ∀ i : Fin 4, partialDeriv μ (fun v : Fin 4 → ℝ => v i) u =
      if i = μ then 1 else 0 := fun i => partialDeriv_coord μ i u
  have hterm : ∀ i j : Fin 4, partialDeriv μ (fun v : Fin 4 → ℝ => A i j * v i * v j) u =
      A i j * ((if i = μ then 1 else 0) * u j + u i * (if j = μ then 1 else 0)) := by
    intro i j
    have h1 : (fun v : Fin 4 → ℝ => A i j * v i * v j) =
        fun v => A i j * (v i * v j) := by ext v; ring
    rw [h1, partialDeriv_const_mul μ _ ((hd i).fun_mul (hd j)), partialDeriv_mul μ (hd i) (hd j),
      hpd i, hpd j]
  have hsum : partialDeriv μ (quadForm4 A) u =
      ∑ i : Fin 4, ∑ j : Fin 4, partialDeriv μ (fun v : Fin 4 → ℝ => A i j * v i * v j) u := by
    have h1 := partialDeriv_sum (n := 4) Finset.univ
      (f := fun i (v : Fin 4 → ℝ) => ∑ j : Fin 4, A i j * v i * v j) (x := u) μ
      (fun i _ => DifferentiableAt.fun_sum fun j _ => ((hd i).const_mul _).fun_mul (hd j))
    refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact partialDeriv_sum Finset.univ μ fun j _ => ((hd i).const_mul _).fun_mul (hd j)
  rw [hsum]
  simp only [hterm]
  fin_cases μ <;> simp [Fin.sum_univ_four] <;> ring

/-- Partial derivative (in the vector argument) of a linear form `u ↦ ∑ b, c b u^b`. -/
theorem partialDeriv_linForm4 (c : Fin 4 → ℝ) (μ : Fin 4) (u : Fin 4 → ℝ) :
    partialDeriv μ (fun v : Fin 4 → ℝ => ∑ b : Fin 4, c b * v b) u = c μ := by
  have hco : ∀ i : Fin 4, DifferentiableAt ℝ (fun v : Fin 4 → ℝ => v i) u :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (fun v : Fin 4 → ℝ => c i * v i) u :=
    fun i => (hco i).const_mul _
  rw [partialDeriv_sum Finset.univ μ fun i _ => hd i]
  have : ∀ i : Fin 4, partialDeriv μ (fun v : Fin 4 → ℝ => c i * v i) u =
      c i * (if i = μ then 1 else 0) := fun i => by
    rw [partialDeriv_const_mul μ _ (hco i), partialDeriv_coord]

  simp only [this]
  fin_cases μ <;> simp

/-- The Jacobian of the four first integrals `(E, L, μ², 𝒦)` with respect to the velocity
components `u^b` at a fixed point `x`: row `i`, column `b` is `∂ F_i / ∂ u^b`. -/
noncomputable def kerrIntegralJacobian (M a : ℝ) (x u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i b =>
    match i with
    | 0 => partialDeriv b (kerrEnergy M a x) u
    | 1 => partialDeriv b (kerrAngMom M a x) u
    | 2 => partialDeriv b (kerrMassSq M a x) u
    | 3 => partialDeriv b (kerrCarterQuad M a x) u

/-- **Functional independence of the Kerr first integrals.** The Jacobian determinant of
`(E, L, μ², 𝒦)` with respect to the velocity is `-4 Σ³ sin²θ u^r u^θ`; in particular the four
integrals are functionally independent at every `(x, u)` with `u^r u^θ ≠ 0`. -/
theorem kerrIntegralJacobian_det (hx : x ∈ kerrDomain M a) (u : Fin 4 → ℝ) :
    (kerrIntegralJacobian M a x u).det =
      -4 * kerrSigma a (x 1) (x 2) ^ 3 * Real.sin (x 2) ^ 2 * u 1 * u 2 := by
  set G := kerrBoyerLindquistMatrix M a x with hG
  set K := kerrCarterMatrix M a x with hK
  have hE : ∀ b : Fin 4, partialDeriv b (kerrEnergy M a x) u = -G 0 b := by
    intro b
    change partialDeriv b (fun v => -∑ c : Fin 4, G 0 c * v c) u = _
    rw [partialDeriv_neg (fun v : Fin 4 → ℝ => ∑ c : Fin 4, G 0 c * v c),
      partialDeriv_linForm4]
  have hL : ∀ b : Fin 4, partialDeriv b (kerrAngMom M a x) u = G 3 b := by
    intro b
    exact partialDeriv_linForm4 (fun c => G 3 c) b u
  have hm : ∀ b : Fin 4, partialDeriv b (kerrMassSq M a x) u =
      -∑ c : Fin 4, (G b c + G c b) * u c := by
    intro b
    change partialDeriv b (fun v => -quadForm4 G v) u = _
    rw [partialDeriv_neg (quadForm4 G), partialDeriv_quadForm4]
  have hk : ∀ b : Fin 4, partialDeriv b (kerrCarterQuad M a x) u =
      ∑ c : Fin 4, (K b c + K c b) * u c := fun b => partialDeriv_quadForm4 K b u
  have hJ : kerrIntegralJacobian M a x u = Matrix.of fun i b =>
      match i with
      | 0 => -G 0 b
      | 1 => G 3 b
      | 2 => -∑ c : Fin 4, (G b c + G c b) * u c
      | 3 => ∑ c : Fin 4, (K b c + K c b) * u c := by
    ext i b
    fin_cases i
    · exact hE b
    · exact hL b
    · exact hm b
    · exact hk b
  obtain ⟨hS, hD, hs⟩ := kerr_domain_facts hx
  have hS' := hS.ne'
  have hD' := hD.ne'
  have hc : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (x 2); linarith
  rw [hJ, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, Matrix.of_apply, Fin.sum_univ_four, hG, hK,
    kerrCarterMatrix, kerrBoyerLindquistMatrix]
  simp only [kerrSigma, kerrDelta, hc]
  norm_num
  set S := x 1 ^ 2 + a ^ 2 * (1 - Real.sin (x 2) ^ 2) with hSd
  set D := x 1 ^ 2 - 2 * M * x 1 + a ^ 2 with hDd
  field_simp
  rw [hSd, hDd]
  ring
end Independence

section Shadow

/-- The normalised Kerr photon radial potential (`E = 1`, `ξ = L/E`, `η = Q/E²`):
`R(r) = (r² + a² - a ξ)² - Δ(r) (η + (ξ - a)²)`. -/
def kerrRadialPotential (M a ξ η r : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2 - a * ξ) ^ 2 - kerrDelta M a r * (η + (ξ - a) ^ 2)

/-- `r`-derivative of the photon radial potential. -/
theorem hasDerivAt_kerrRadialPotential (M a ξ η r : ℝ) :
    HasDerivAt (kerrRadialPotential M a ξ η)
      (4 * r * (r ^ 2 + a ^ 2 - a * ξ) - 2 * (r - M) * (η + (ξ - a) ^ 2)) r := by
  have h1 : HasDerivAt (fun r : ℝ => (r ^ 2 + a ^ 2 - a * ξ) ^ 2)
      (2 * (r ^ 2 + a ^ 2 - a * ξ) * (2 * r)) r := by
    have hq := (hasDerivAt_pow 2 r).add_const (a ^ 2 - a * ξ)
    have := hq.fun_mul hq
    convert this using 1
    · ext r; ring
    · push_cast; ring
  have h2 := (hasDerivAt_kerrDelta_r M a r).mul_const (η + (ξ - a) ^ 2)
  have h := h1.sub h2
  unfold kerrRadialPotential
  convert h using 1
  ring

/-- Bardeen's critical impact parameter `ξ_c(r) = (r²(3M - r) - a²(r + M)) / (a (r - M))`. -/
noncomputable def bardeenXi (M a r : ℝ) : ℝ :=
  (r ^ 2 * (3 * M - r) - a ^ 2 * (r + M)) / (a * (r - M))

/-- Bardeen's critical Carter parameter `η_c(r) = r³ (4 a² M - r (r - 3M)²) / (a² (r - M)²)`. -/
noncomputable def bardeenEta (M a r : ℝ) : ℝ :=
  r ^ 3 * (4 * a ^ 2 * M - r * (r - 3 * M) ^ 2) / (a ^ 2 * (r - M) ^ 2)

/-- **Double-root locus of the photon radial potential.** For `a ≠ 0` and `r ≠ M`, Bardeen's critical
parameters `(ξ_c(r), η_c(r))` make `r` a double root of the photon radial potential:
`R(r) = 0` and `R'(r) = 0`. -/
theorem bardeen_critical {M a r : ℝ} (ha : a ≠ 0) (hr : r ≠ M) :
    kerrRadialPotential M a (bardeenXi M a r) (bardeenEta M a r) r = 0 ∧
      4 * r * (r ^ 2 + a ^ 2 - a * bardeenXi M a r) -
        2 * (r - M) * (bardeenEta M a r + (bardeenXi M a r - a) ^ 2) = 0 := by
  have hrM : r - M ≠ 0 := sub_ne_zero.mpr hr
  unfold kerrRadialPotential bardeenXi bardeenEta kerrDelta
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **The photon radial potential is the separated radial equation.** For a null vector `u`
(`μ² = 0`) with `E ≠ 0`, the separated radial identity `kerr_radial_separation` reads
`Σ² (u^r)² = E² R(r)` with `ξ = L/E` and `η = Q/E²`, where `Q = 𝒦 - (L - aE)²` is Carter's
constant. -/
theorem kerr_photon_radial_potential {M a : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (u : Fin 4 → ℝ) (hnull : kerrMassSq M a x u = 0) (hE : kerrEnergy M a x u ≠ 0) :
    kerrSigma a (x 1) (x 2) ^ 2 * u 1 ^ 2 =
      kerrEnergy M a x u ^ 2 * kerrRadialPotential M a
        (kerrAngMom M a x u / kerrEnergy M a x u)
        ((kerrCarterQuad M a x u - (kerrAngMom M a x u - a * kerrEnergy M a x u) ^ 2) /
          kerrEnergy M a x u ^ 2) (x 1) := by
  rw [kerr_radial_separation hx u, hnull]
  unfold kerrRadialPotential
  generalize kerrEnergy M a x u = E at *
  generalize kerrAngMom M a x u = L
  generalize kerrCarterQuad M a x u = K
  field_simp
  ring

end Shadow

end PseudoRiemannian
