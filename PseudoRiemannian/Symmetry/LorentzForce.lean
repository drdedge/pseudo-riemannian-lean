import PseudoRiemannian.Symmetry.KillingTensor

/-!
# Killing-tensor first integrals for charged particles (Lorentz force)

A charged test particle with charge-to-mass ratio `e = q/m` in a field `F_{ab}` moves on a curve
with `γ''^ρ + Γ^ρ_{μν} γ'^μ γ'^ν = e g^{ρc} F_{cd} γ'^d`, i.e. `u^ν ∇_ν u^ρ = e F^ρ_d u^d`
(parameter = proper time `τ`, `γ' = u`; equivalently parameter `τ/m` with `e = q`). With the
library's `faraday` (`F = dA`) and signature `(-+++)` this is the MTW/Wald sign; the opposite
convention only replaces `e` by `-e`, and no theorem here depends on the sign of `e`.
`IsLorentzCurve` imposes no normalisation or causal character on `γ'`, so the results also cover
constant curves and do not assume a timelike trajectory.

## Main results

* `MetricField.IsLorentzForceAt`, `MetricField.IsLorentzCurve`: the equation of motion.
* `MetricField.killingTensorInner_const_lorentz`: if `K` is a Killing tensor along the curve and
  the force does no "`K`-work", `K_{ab}(w^a v^b + v^a w^b) = 0` for `w = g⁻¹ F v` and every `v`,
  then `K_{ab} γ'^a γ'^b` is constant.
* `MetricField.lorentz_alignment_of_mixed`: an inverse-free sufficient condition for that
  hypothesis. If `K_{ab} = g_{ac} L^c_b` with `K` symmetric and the matrix
  `(Lᵀ F)_{bd} = L^c_b F_{cd}` has zero symmetric part (`L` commutes with `F` with the index
  placement fixed by `g`), the force term vanishes.
-/

namespace PseudoRiemannian

open Matrix

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- The Lorentz-force equation with charge-to-mass ratio `e` at parameter `s`:
`γ''^ρ + Γ^ρ_{μν} γ'^μ γ'^ν = e g^{ρc} F_{cd} γ'^d`. -/
def IsLorentzForceAt (F : (Fin n → ℝ) → Fin n → Fin n → ℝ) (e : ℝ) (γ : ℝ → Fin n → ℝ)
    (s : ℝ) : Prop :=
  ∀ ρ : Fin n, curveAcc γ ρ s +
    ∑ μ : Fin n, ∑ ν : Fin n, g.christoffel ρ μ ν (γ s) * curveVel γ μ s * curveVel γ ν s =
      e * ∑ c : Fin n, ∑ d : Fin n, g.inv (γ s) ρ c * F (γ s) c d * curveVel γ d s

/-- A charged-particle trajectory on the parameter set `I`, staying in the chart. -/
def IsLorentzCurve (F : (Fin n → ℝ) → Fin n → Fin n → ℝ) (e : ℝ) (γ : ℝ → Fin n → ℝ)
    (I : Set ℝ) : Prop :=
  ∀ s ∈ I, γ s ∈ g.domain ∧ g.IsLorentzForceAt F e γ s

/-- At `e = 0` the Lorentz-force equation is the geodesic equation. -/
theorem isGeodesicAt_of_isLorentzForceAt_zero {F : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {γ : ℝ → Fin n → ℝ} {s : ℝ} (h : g.IsLorentzForceAt F 0 γ s) : g.IsGeodesicAt γ s := by
  intro ρ
  have := h ρ
  rw [zero_mul] at this
  exact this

/-- **Quadratic first integral for charged particles.** Along a Lorentz-force curve on a convex
`I`, `K_{ab} γ'^a γ'^b` is constant if `K` is a Killing tensor along the curve and the force term
`K_{ab}(w^a v^b + v^a w^b)`, `w = g⁻¹ F v`, vanishes for every `v`. -/
theorem killingTensorInner_const_lorentz {K F : (Fin n → ℝ) → Fin n → Fin n → ℝ} {e : ℝ}
    {γ : ℝ → Fin n → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hK : ∀ s ∈ I, ∀ a b : Fin n, DifferentiableAt ℝ (fun y => K y a b) (γ s))
    (hγ : ∀ s ∈ I, ∀ μ : Fin n, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hKill : ∀ s ∈ I, g.IsKillingTensorAt K (γ s))
    (hcurve : g.IsLorentzCurve F e γ I)
    (hAlign : ∀ s ∈ I, ∀ v : Fin n → ℝ, ∑ a : Fin n, ∑ b : Fin n, K (γ s) a b *
      ((∑ c : Fin n, ∑ d : Fin n, g.inv (γ s) a c * F (γ s) c d * v d) * v b +
        v a * (∑ c : Fin n, ∑ d : Fin n, g.inv (γ s) b c * F (γ s) c d * v d)) = 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    killingTensorInner K γ s₁ = killingTensorInner K γ s₂ := by
  refine const_on_convex_of_hasDerivAt_zero' hI (fun s hs => ?_) hs₁ hs₂
  have h := g.hasDerivAt_killingTensorInner_eq_cubic_add_force (hK s hs) (hγ s hs)
    (fun ρ => e * ∑ c : Fin n, ∑ d : Fin n, g.inv (γ s) ρ c * F (γ s) c d * curveVel γ d s)
    (hcurve s hs).2
  have hcub := g.cubic_covDeriv_eq_zero_of_isKillingTensorAt (hKill s hs)
    (fun μ => curveVel γ μ s)
  have hal := hAlign s hs (fun μ => curveVel γ μ s)
  have hF : ∀ Wv : Fin n → ℝ, ∑ a : Fin n, ∑ b : Fin n, K (γ s) a b *
      (e * Wv a * curveVel γ b s + curveVel γ a s * (e * Wv b)) =
      e * ∑ a : Fin n, ∑ b : Fin n, K (γ s) a b *
        (Wv a * curveVel γ b s + curveVel γ a s * Wv b) := by
    intro Wv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hF' := hF (fun a => ∑ c : Fin n, ∑ d : Fin n, g.inv (γ s) a c * F (γ s) c d * curveVel γ d s)
  beta_reduce at h hcub hal hF'
  rw [hF', hal, mul_zero, add_zero, hcub] at h
  exact h

/-- **Inverse-free alignment criterion.** At a point of the chart, let `K_{ab} = g_{ac} L^c_b` be
symmetric, and let `L^c_b F_{cd} + L^c_d F_{cb} = 0`. Then the Lorentz-force term
`K_{ab}(w^a v^b + v^a w^b)`, `w = g⁻¹ F v`, vanishes for every `v`. -/
theorem lorentz_alignment_of_mixed {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {K L F : Fin n → Fin n → ℝ}
    (hKL : ∀ a b, K a b = ∑ c : Fin n, g.val x a c * L c b) (hKs : ∀ a b, K a b = K b a)
    (hLF : ∀ b d, ∑ c : Fin n, L c b * F c d + ∑ c : Fin n, L c d * F c b = 0)
    (v : Fin n → ℝ) :
    ∑ a : Fin n, ∑ b : Fin n, K a b *
      ((∑ c : Fin n, ∑ d : Fin n, g.inv x a c * F c d * v d) * v b +
        v a * (∑ c : Fin n, ∑ d : Fin n, g.inv x b c * F c d * v d)) = 0 := by
  set Km : Matrix (Fin n) (Fin n) ℝ := Matrix.of K
  set Lm : Matrix (Fin n) (Fin n) ℝ := Matrix.of L
  set Fm : Matrix (Fin n) (Fin n) ℝ := Matrix.of F
  set w : Fin n → ℝ := g.inv x *ᵥ (Fm *ᵥ v) with hw
  have hwa : ∀ a, (∑ c : Fin n, ∑ d : Fin n, g.inv x a c * F c d * v d) = w a := by
    intro a
    simp only [hw, Matrix.mulVec, dotProduct, Fm, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  simp only [hwa]
  -- `K = Lᵀ g` (symmetry of `K` and of `g`)
  have hKm : Km = Lmᵀ * g.val x := by
    ext a b
    simp only [Km, Lm, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hKs, hKL]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [(g.symm x hx).apply c b]
    ring
  -- the quadratic form of `Lᵀ F` vanishes
  have hq : v ⬝ᵥ ((Lmᵀ * Fm) *ᵥ v) = 0 := by
    have hA : Lmᵀ * Fm + (Lmᵀ * Fm)ᵀ = 0 := by
      ext b d
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Lm, Fm,
        Matrix.of_apply, Matrix.zero_apply]
      exact hLF b d
    have h1 : v ⬝ᵥ ((Lmᵀ * Fm)ᵀ *ᵥ v) = v ⬝ᵥ ((Lmᵀ * Fm) *ᵥ v) := by
      rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
    have h2 : v ⬝ᵥ ((Lmᵀ * Fm + (Lmᵀ * Fm)ᵀ) *ᵥ v) = 0 := by
      rw [hA, Matrix.zero_mulVec, dotProduct_zero]
    rw [Matrix.add_mulVec, dotProduct_add, h1] at h2
    linarith
  have hKw : v ⬝ᵥ (Km *ᵥ w) = 0 := by
    have hKw' : Km *ᵥ w = (Lmᵀ * Fm) *ᵥ v := by
      rw [hKm, hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Lmᵀ),
        g.mul_inv hx, Matrix.mul_one]
    rw [hKw']
    exact hq
  have hsym : w ⬝ᵥ (Km *ᵥ v) = v ⬝ᵥ (Km *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    congr 2
    ext a b
    simp only [Km, Matrix.transpose_apply, Matrix.of_apply]
    exact hKs b a
  have hsplit : ∑ a : Fin n, ∑ b : Fin n, K a b * (w a * v b + v a * w b) =
      w ⬝ᵥ (Km *ᵥ v) + v ⬝ᵥ (Km *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Km, Matrix.of_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hsplit, hsym, hKw, add_zero]

end MetricField

end PseudoRiemannian
