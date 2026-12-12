import PseudoRiemannian.Solutions.FLRW
import PseudoRiemannian.Basic.WeylKretschmann
import PseudoRiemannian.NP.Metric

/-!
# Conformal flatness of FLRW spacetime

We prove that the 4D Friedmann–Lemaître–Robertson–Walker metric `flrw a k ha` is conformally
flat on its coordinate chart: every component of its `(0, 4)` Weyl tensor vanishes
(`flrw_weyl_eq_zero`).

With `n = 4` the definition `MetricField.weyl` reads
`C_{αβμν} = R_{αβμν} - (1/2)(g_{αμ}R_{βν} - g_{αν}R_{βμ} - g_{βμ}R_{αν} + g_{βν}R_{αμ})
  + (R/6)(g_{αμ}g_{βν} - g_{αν}g_{βμ})`.

Strategy:
* Since the metric and the Ricci tensor are diagonal, and `R^ρ_{σμν} = 0` unless `ρ ≠ σ` and
  `{ρ, σ} = {μ, ν}`, every term vanishes unless `(μ, ν) = (α, β)` or `(μ, ν) = (β, α)`.
* By antisymmetry in the last pair it suffices to treat `C_{αβαβ}` with `α ≠ β`, which is a
  direct computation from the explicit sectional curvatures, Ricci components and scalar
  curvature: writing `A = a''/a` and `B = ((a')² + k)/a²`, one finds
  `C_{0j0j} = g_{00} g_{jj} (A - (3A + (A + 2B))/2 + (A + B)) = 0` and
  `C_{ijij} = g_{ii} g_{jj} (B - (A + 2B) + (A + B)) = 0`.
-/

namespace PseudoRiemannian

section Weyl

variable {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}

private lemma flrw_val_diag' (x : Fin 4 → ℝ) (i : Fin 4) :
    (flrw a k ha).val x i i = (flrwDiag a k ha).diag i x :=
  DiagonalMetric.toMetricField_val_diag _ x i

private lemma flrw_val_offDiag' (x : Fin 4 → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    (flrw a k ha).val x i j = 0 :=
  DiagonalMetric.toMetricField_val_offDiag _ x hij

private lemma flrw_riemannLower' (α σ μ ν : Fin 4) (x : Fin 4 → ℝ) :
    (flrw a k ha).riemannLower α σ μ ν x =
      (flrwDiag a k ha).diag α x * (flrw a k ha).riemann α σ μ ν x :=
  DiagonalMetric.riemannLower_diag _ α σ μ ν x

/-- The sectional Weyl components `C_{αβαβ}` (`α ≠ β`) of FLRW spacetime vanish. -/
private lemma flrw_weyl_pair {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {α β : Fin 4} (hαβ : α ≠ β) :
    (flrw a k ha).weyl α β α β x = 0 := by
  unfold MetricField.weyl
  rw [flrw_riemannLower', flrw_val_offDiag' x hαβ, flrw_val_offDiag' x (Ne.symm hαβ),
    flrw_scalarCurvature hx]
  rcases eq_or_ne α 0 with rfl | hα
  · have hβ : β ≠ 0 := Ne.symm hαβ
    rw [flrw_riemann_0j0j hx hβ, flrw_ricci_00 hx, flrw_ricci_spatial hx hβ]
    simp only [flrw_val_diag', flrwDiag_diag_0, Nat.cast_ofNat]
    ring
  · rcases eq_or_ne β 0 with rfl | hβ
    · rw [flrw_riemann_j0j0 hx hα, flrw_ricci_00 hx, flrw_ricci_spatial hx hα]
      simp only [flrw_val_diag', flrwDiag_diag_0, Nat.cast_ofNat]
      ring
    · rw [flrw_riemann_ijij hx hα hβ hαβ, flrw_ricci_spatial hx hα, flrw_ricci_spatial hx hβ]
      simp only [flrw_val_diag', Nat.cast_ofNat]
      ring

/-- Weyl components of FLRW spacetime whose last pair is not a permutation of the first pair
vanish. -/
private lemma flrw_weyl_eq_zero_of_not_pair {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {α β μ ν : Fin 4} (h1 : ¬(α = μ ∧ β = ν)) (h2 : ¬(α = ν ∧ β = μ)) :
    (flrw a k ha).weyl α β μ ν x = 0 := by
  have hR : (flrw a k ha).riemann α β μ ν x = 0 :=
    flrw_riemann_eq_zero_of_ne hx (by rintro ⟨_, h | h⟩; exacts [h1 h, h2 h])
  have hgr : ∀ {i j p q : Fin 4}, ¬(i = j ∧ p = q) →
      (flrw a k ha).val x i j * (flrw a k ha).ricci p q x = 0 := by
    intro i j p q h
    by_cases hij : i = j
    · rw [flrw_ricci_offDiag hx (fun hpq => h ⟨hij, hpq⟩), mul_zero]
    · rw [flrw_val_offDiag' x hij, zero_mul]
  have hgg : ∀ {i j p q : Fin 4}, ¬(i = j ∧ p = q) →
      (flrw a k ha).val x i j * (flrw a k ha).val x p q = 0 := by
    intro i j p q h
    by_cases hij : i = j
    · rw [flrw_val_offDiag' x (fun hpq => h ⟨hij, hpq⟩), mul_zero]
    · rw [flrw_val_offDiag' x hij, zero_mul]
  have h3 : ¬(β = μ ∧ α = ν) := fun h => h2 ⟨h.2, h.1⟩
  have h4 : ¬(β = ν ∧ α = μ) := fun h => h1 ⟨h.2, h.1⟩
  unfold MetricField.weyl
  rw [flrw_riemannLower', hR, mul_zero, hgr h1, hgr h2, hgr h3, hgr h4, hgg h1, hgg h2]
  ring

/-- **FLRW spacetime is conformally flat**: every component `C_{αβμν}` of the Weyl tensor of
the 4D FLRW metric `flrw a k ha` vanishes on the chart `flrwDomain a k`. -/
theorem flrw_weyl_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) (α β μ ν : Fin 4) :
    (flrw a k ha).weyl α β μ ν x = 0 := by
  by_cases hμν : μ = ν
  · subst hμν
    have h := (flrw a k ha).weyl_antisymm_last α β μ μ x
    linarith
  by_cases h1 : α = μ ∧ β = ν
  · obtain ⟨rfl, rfl⟩ := h1
    exact flrw_weyl_pair hx hμν
  by_cases h2 : α = ν ∧ β = μ
  · obtain ⟨rfl, rfl⟩ := h2
    rw [(flrw a k ha).weyl_antisymm_last, flrw_weyl_pair hx (Ne.symm hμν), neg_zero]
  exact flrw_weyl_eq_zero_of_not_pair hx h1 h2

/-- **FLRW is Petrov type O** (conformally flat) at every point of the chart. -/
theorem flrw_isPetrovO {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) : (flrw a k ha).IsPetrovO x := by
  funext α β μ ν
  exact flrw_weyl_eq_zero hx α β μ ν

/-- In FLRW every Weyl scalar vanishes in every null tetrad. -/
theorem flrw_psi_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    (T : NP.NullTetrad ((flrw a k ha).val x)) :
    T.psi0 ((flrw a k ha).weylT x) = 0 ∧ T.psi1 ((flrw a k ha).weylT x) = 0 ∧
      T.psi2 ((flrw a k ha).weylT x) = 0 ∧ T.psi3 ((flrw a k ha).weylT x) = 0 ∧
      T.psi4 ((flrw a k ha).weylT x) = 0 :=
  NP.IsTypeO.psi_eq_zero (flrw_isPetrovO hx) T

end Weyl

end PseudoRiemannian
