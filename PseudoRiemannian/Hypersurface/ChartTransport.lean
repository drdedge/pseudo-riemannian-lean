import PseudoRiemannian.Basic.Diffeomorphism
import PseudoRiemannian.Hypersurface.Constraints
import PseudoRiemannian.Hypersurface.Raychaudhuri
import PseudoRiemannian.Hypersurface.LevelSet

/-!
# Chart transport of hypersurface curvature, constraint, and Raychaudhuri equations

Given a general `C^2` pseudo-Riemannian metric `g : MetricField (m + 1)` and a `C^3` local
diffeomorphism `Φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)` pulling `g` back to a Gaussian normal
metric `gn : GaussianNormalMetric m s` (`Φ^* g = gn.toMetricField`), the tensoriality of curvature
under diffeomorphisms (`PseudoRiemannian.Basic.Diffeomorphism`) transports the Gauss, Codazzi,
Hamiltonian constraint, momentum constraint, scalar curvature, and Raychaudhuri equations from
Gaussian normal coordinates to the general chart of `g`.

## Main theorems (in `PseudoRiemannian.GaussianNormalMetric`)
* `transport_scalarCurvature`
* `transport_hamiltonian_constraint`
* `transport_momentum_constraint`
* `transport_gauss_equation`
* `transport_codazzi_equation`
* `transport_raychaudhuri`
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace GaussianNormalMetric

variable {m : ℕ} {s : ℝ}

/-- Smoothness of `gn.toMetricField` inherited from `g` via a `C^3` local diffeomorphism `Φ`
with `Φ^* g = gn.toMetricField`. -/
private theorem isSmooth_of_pullback {g : MetricField (m + 1)} {gn : GaussianNormalMetric m s}
    {Φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    {hmaps : Set.MapsTo Φ gn.domain g.domain}
    {hJ : ∀ x ∈ gn.domain, (jacobian Φ x).det ≠ 0}
    (hpull : g.pullback Φ gn.domain gn.isOpen_domain hmaps hJ = gn.toMetricField)
    (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ gn.domain) :
    gn.toMetricField.IsSmooth 2 := by
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  exact hpull ▸ g.pullback_isSmooth Φ gn.domain gn.isOpen_domain hmaps hJ hg (h21.symm ▸ hΦ)

/-- **Chart transport of scalar curvature**: if `Φ^* g = gn.toMetricField`, then
`g.scalarCurvature (Φ x) = gn.toMetricField.scalarCurvature x`. -/
theorem transport_scalarCurvature (g : MetricField (m + 1)) (gn : GaussianNormalMetric m s)
    (Φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (hmaps : Set.MapsTo Φ gn.domain g.domain)
    (hJ : ∀ x ∈ gn.domain, (jacobian Φ x).det ≠ 0)
    (hpull : g.pullback Φ gn.domain gn.isOpen_domain hmaps hJ = gn.toMetricField)
    (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ gn.domain)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    g.scalarCurvature (Φ x) = gn.toMetricField.scalarCurvature x := by
  rw [← hpull, g.pullback_scalarCurvature Φ gn.domain gn.isOpen_domain hmaps hJ hx hg hΦ]

/-- **Chart transport of the Hamiltonian constraint**:
`G_{μν}(Φ x) (∂_0 Φ^μ) (∂_0 Φ^ν) = (1 / 2) * (-s * \hat{R} + K² - K_{ij} K^{ij})`. -/
theorem transport_hamiltonian_constraint (g : MetricField (m + 1)) (gn : GaussianNormalMetric m s)
    (Φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (hmaps : Set.MapsTo Φ gn.domain g.domain)
    (hJ : ∀ x ∈ gn.domain, (jacobian Φ x).det ≠ 0)
    (hpull : g.pullback Φ gn.domain gn.isOpen_domain hmaps hJ = gn.toMetricField)
    (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ gn.domain)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        g.einstein μ ν (Φ x) * jacobian Φ x μ 0 * jacobian Φ x ν 0 =
      (1 / 2 : ℝ) * (-s * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
        (gn.meanCurv x) ^ 2 - gn.extCurvNormSq x) := by
  have hgn := isSmooth_of_pullback hpull hg hΦ
  have hE := g.pullback_einstein Φ gn.domain gn.isOpen_domain hmaps hJ hx hg hΦ 0 0
  rw [hpull, gn.hamiltonian_constraint hx hgn] at hE
  rw [hE]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- **Chart transport of the momentum constraint**:
`G_{μν}(Φ x) (∂_0 Φ^μ) (∂_{i+1} Φ^ν) = (\hat{\nabla} · K)_i - ∂_{i+1} K`. -/
theorem transport_momentum_constraint (g : MetricField (m + 1)) (gn : GaussianNormalMetric m s)
    (Φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (hmaps : Set.MapsTo Φ gn.domain g.domain)
    (hJ : ∀ x ∈ gn.domain, (jacobian Φ x).det ≠ 0)
    (hpull : g.pullback Φ gn.domain gn.isOpen_domain hmaps hJ = gn.toMetricField)
    (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ gn.domain)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i : Fin m) :
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        g.einstein μ ν (Φ x) * jacobian Φ x μ 0 * jacobian Φ x ν i.succ =
      (gn.sliceMetric (x 0)).divTensor02
          (fun y a b => gn.extCurv a b (Fin.cons (x 0) y)) i (Fin.tail x) -
        partialDeriv i.succ gn.meanCurv x := by
  have hgn := isSmooth_of_pullback hpull hg hΦ
  have hE := g.pullback_einstein Φ gn.domain gn.isOpen_domain hmaps hJ hx hg hΦ 0 i.succ
  rw [hpull, gn.momentum_constraint hx hgn i] at hE
  rw [hE]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- **Chart transport of the Gauss equation**:
`R_{μνρσ}(Φ x) e_i^μ e_j^ν e_k^ρ e_l^σ = \hat{R}_{ijkl} + s (K_{il} K_{jk} - K_{ik} K_{jl})`. -/
theorem transport_gauss_equation (g : MetricField (m + 1)) (gn : GaussianNormalMetric m s)
    (Φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (hmaps : Set.MapsTo Φ gn.domain g.domain)
    (hJ : ∀ x ∈ gn.domain, (jacobian Φ x).det ≠ 0)
    (hpull : g.pullback Φ gn.domain gn.isOpen_domain hmaps hJ = gn.toMetricField)
    (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ gn.domain)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j k l : Fin m) :
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        g.riemannLower μ ν ρ σ (Φ x) * jacobian Φ x μ i.succ * jacobian Φ x ν j.succ *
          jacobian Φ x ρ k.succ * jacobian Φ x σ l.succ =
      (gn.sliceMetric (x 0)).riemannLower i j k l (Fin.tail x) +
        s * (gn.extCurv i l x * gn.extCurv j k x - gn.extCurv i k x * gn.extCurv j l x) := by
  have hgn := isSmooth_of_pullback hpull hg hΦ
  have hR := g.pullback_riemannLower Φ gn.domain gn.isOpen_domain hmaps hJ hx hg hΦ
    i.succ j.succ k.succ l.succ
  rw [hpull, gn.gauss_equation hx hgn i j k l] at hR
  rw [hR]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring

/-- **Chart transport of the Codazzi equation**:
`R_{μνρσ}(Φ x) n^μ e_i^ν e_j^ρ e_k^σ = \hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik}`. -/
theorem transport_codazzi_equation (g : MetricField (m + 1)) (gn : GaussianNormalMetric m s)
    (Φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (hmaps : Set.MapsTo Φ gn.domain g.domain)
    (hJ : ∀ x ∈ gn.domain, (jacobian Φ x).det ≠ 0)
    (hpull : g.pullback Φ gn.domain gn.isOpen_domain hmaps hJ = gn.toMetricField)
    (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ gn.domain)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j k : Fin m) :
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        g.riemannLower μ ν ρ σ (Φ x) * jacobian Φ x μ 0 * jacobian Φ x ν i.succ *
          jacobian Φ x ρ j.succ * jacobian Φ x σ k.succ =
      (gn.sliceMetric (x 0)).covDerivTensor02
          (fun y a b => gn.extCurv a b (Fin.cons (x 0) y)) k i j (Fin.tail x) -
        (gn.sliceMetric (x 0)).covDerivTensor02
          (fun y a b => gn.extCurv a b (Fin.cons (x 0) y)) j i k (Fin.tail x) := by
  have hgn := isSmooth_of_pullback hpull hg hΦ
  have hR := g.pullback_riemannLower Φ gn.domain gn.isOpen_domain hmaps hJ hx hg hΦ
    0 i.succ j.succ k.succ
  rw [hpull, gn.codazzi_equation hx hgn i j k] at hR
  rw [hR]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring

/-- **Chart transport of the Raychaudhuri equation**:
`∂_0 θ = -(R_{μν}(Φ x) (∂_0 Φ^μ) (∂_0 Φ^ν)) - (1 / m) θ² - σ_{ij} σ^{ij}`
(valid for `1 ≤ m` and arbitrary `s` with `s² = 1`, matching `gn.raychaudhuri_equation`). -/
theorem transport_raychaudhuri (g : MetricField (m + 1)) (gn : GaussianNormalMetric m s)
    (hm : 1 ≤ m) (Φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (hmaps : Set.MapsTo Φ gn.domain g.domain)
    (hJ : ∀ x ∈ gn.domain, (jacobian Φ x).det ≠ 0)
    (hpull : g.pullback Φ gn.domain gn.isOpen_domain hmaps hJ = gn.toMetricField)
    (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ gn.domain)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    partialDeriv 0 gn.expansion x =
      -(∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          g.ricci μ ν (Φ x) * jacobian Φ x μ 0 * jacobian Φ x ν 0) -
        (1 / (m : ℝ)) * (gn.expansion x) ^ 2 - gn.shearNormSq x := by
  have hgn := isSmooth_of_pullback hpull hg hΦ
  have hRic := g.pullback_ricci Φ gn.domain gn.isOpen_domain hmaps hJ hx hg hΦ 0 0
  rw [hpull] at hRic
  have hRic' : gn.toMetricField.ricci 0 0 x =
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        g.ricci μ ν (Φ x) * jacobian Φ x μ 0 * jacobian Φ x ν 0 := by
    rw [hRic]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [gn.raychaudhuri_equation hm hx hgn, hRic']

end GaussianNormalMetric

end PseudoRiemannian
