import PseudoRiemannian.Matter.EnergyConditions.CausalStructure
import PseudoRiemannian.Matter.EnergyConditions.Caustic

/-!
# Chart-Level Congruence Breakdown: the Focusing Half of Hawking- and Penrose-Type Arguments

This file builds chart-level congruence-breakdown theorems (timelike with the strong energy
condition SEC; null with the null energy condition NEC and arbitrary cosmological constant `Λ`)
on top of `CausalStructure.lean` and the finite-parameter Riccati caustic lemma `Caustic.lean`.
The file name is historical: these are the local, focusing half of the Hawking and Penrose
arguments, NOT the Hawking or Penrose singularity theorems. They do not prove geodesic
incompleteness of a spacetime (there is no global hyperbolicity, Cauchy surface, compactness, or
maximal-curve argument), and breakdown in this sense also occurs in complete spacetimes (e.g.
inward radial null rays in Minkowski space leave the chart or focus). The theorems were formerly
named `hawking_*` / `penrose_*`; those names are kept as deprecated aliases.

1. **Timelike congruence breakdown under SEC** (`G_{μν} = κ² T_{μν}`, so `Λ = 0`):
   * `MetricField.IsFutureCompleteCongruence`: a smooth integral curve defined for all parameters
     `t ≥ 0` and staying in `g.domain`.
   * `MetricField.timelike_congruence_breakdown_of_sec` and
     `MetricField.timelike_congruence_breakdown_of_sec_4d`: a geodesic, irrotational unit timelike
     congruence with `θ(γ 0) < 0` cannot remain a smooth integral curve in `g.domain` for all
     `t ≥ 0` (`¬ IsFutureCompleteCongruence`), and in 4D every smooth extension on `[0, T]`
     satisfies `T < -3 / θ(γ 0)`. (Formerly `hawking_timelike_incompleteness_of_sec[_4d]`.)
   * `MetricField.timelike_slice_caustic_bound_4d`: uniform slice bound — if `θ ≤ θ_max < 0` on
     a set `S`, every integral curve starting in `S` on `[0, τ]` satisfies `τ < -3 / θ_max`.
     (Formerly `hawking_slice_caustic_bound_4d`.)

2. **Null congruence breakdown under NEC (arbitrary `Λ`)**:
   * `MetricField.IsTwistFreeAffineNullCongruence`: a nonvanishing, affinely parameterized null
     geodesic congruence whose lowered 1-form `k♭` is closed (`∇_β k_α` symmetric), which is
     stronger than hypersurface orthogonality.
   * `MetricField.IsTrappedNullPair`: a pair `(kPlus, kMinus)` of such congruences on an arbitrary
     set `S` with `θ± < 0` and `g(kPlus, kMinus) < 0` on `S` (no time orientation is encoded).
   * `MetricField.null_pair_congruence_breakdown_of_nec` and
     `MetricField.null_pair_congruence_breakdown_of_nec_4d`: under
     `G_{μν} + Λ g_{μν} = κ² T_{μν}` with NEC (any `Λ ∈ ℝ`), neither field of an
     `IsTrappedNullPair` can be future-complete in the above sense, and in 4D any smooth
     intervals `[0, T₊]`, `[0, T₋]` satisfy `T₊ < -2 / θ₊(0)` and `T₋ < -2 / θ₋(0)`.
     (Formerly `penrose_trapped_surface_null_incompleteness[_4d]`.)
   * `MetricField.velGradLower_eq_partialDeriv_lowerVec` and
     `MetricField.twistFree_and_geodesic_of_closed_null`: any `C^1` null vector field with closed
     lowered 1-form `∂_β k_α = ∂_α k_β` is automatically twist-free (in the sense above) and
     affinely geodesic.
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-! ### 1. Congruence completeness & timelike congruence breakdown (SEC) -/

/-- A curve `γ : ℝ → Fin n → ℝ` is a future-complete integral curve of a vector field `v` on
`g.domain` if for every parameter `t ≥ 0`, `γ t ∈ g.domain` and `HasDerivAt γ (v (γ t)) t`.
This is a chart-level notion (smooth integral curve inside the chart for all `t ≥ 0`), not
geodesic completeness of a spacetime. -/
def IsFutureCompleteCongruence (v : (Fin n → ℝ) → (Fin n → ℝ)) (γ : ℝ → Fin n → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → γ t ∈ g.domain ∧ HasDerivAt γ (v (γ t)) t

/-- **Timelike congruence breakdown under SEC (general dimension `n = m + 1 ≥ 3`)**:
on a `C^2` chart metric with an `OrthonormalCoframe m g (-1)` (`2 ≤ m`), a geodesic, irrotational
unit timelike congruence `u` solving `G_{μν} = κ² T_{μν}` (so `Λ = 0`) with the Strong Energy
Condition and negative initial expansion `θ₀ = θ(γ 0) < 0` cannot remain a smooth integral curve
inside `g.domain` for all `t ≥ 0` (`¬ IsFutureCompleteCongruence`): the congruence focuses to a
caustic or leaves the chart. This is the local focusing half of the Hawking argument, not the
Hawking singularity theorem, and it does not prove geodesic incompleteness of a spacetime. -/
theorem timelike_congruence_breakdown_of_sec {m : ℕ} (hm : 2 ≤ m)
    {g : MetricField (m + 1)} (e : OrthonormalCoframe m g (-1))
    (hg : g.IsSmooth 2)
    {u : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hu : ∀ α : Fin (m + 1), ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y)
    (hgeod : ∀ y ∈ g.domain, ∀ α : Fin (m + 1), g.congruenceAccel u α y = 0)
    {γ : ℝ → Fin (m + 1) → ℝ}
    (hirrot : ∀ t : ℝ, 0 ≤ t →
      ∀ α β : Fin (m + 1), g.congruenceVorticity u α β (γ t) = 0)
    {κ : ℝ} {T : Fin (m + 1) → Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ}
    (hE : ∀ t : ℝ, 0 ≤ t →
      ∀ μ ν : Fin (m + 1), g.einstein μ ν (γ t) = κ ^ 2 * T μ ν (γ t))
    (hsec : ∀ t : ℝ, 0 ≤ t → g.SatisfiesSEC T (γ t))
    (hθ₀ : g.congruenceExpansion u (γ 0) < 0) :
    ¬ g.IsFutureCompleteCongruence u γ := by
  intro hcomplete
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let τ : ℝ := -(m : ℝ) / g.congruenceExpansion u (γ 0)
  have hτ : 0 ≤ τ := by
    dsimp [τ]
    rw [neg_div]
    exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hm_pos.le hθ₀.le)
  have hlt : τ < -(m : ℝ) / g.congruenceExpansion u (γ 0) :=
    g.timelike_caustic_bound_of_sec hm e hg hu hu_unit hgeod hτ
      (fun t ht => hcomplete t ht.1)
      (fun t ht => hirrot t ht.1)
      (fun t ht => hE t ht.1)
      (fun t ht => hsec t ht.1)
      hθ₀
  exact lt_irrefl τ hlt

@[deprecated (since := "2026-12-08")]
alias hawking_timelike_incompleteness_of_sec := timelike_congruence_breakdown_of_sec

/-- **Four-dimensional timelike congruence breakdown under SEC (`n = 4`)**:
a geodesic, irrotational unit timelike congruence `u` solving `G_{μν} = κ² T_{μν}` with SEC and
`θ(γ 0) < 0` cannot remain a smooth integral curve in `g.domain` for all `t ≥ 0`, and any smooth
extension on `[0, T]` satisfies the caustic bound `T < -3 / θ(γ 0)`. Chart-level statement only;
not the Hawking singularity theorem. -/
theorem timelike_congruence_breakdown_of_sec_4d
    {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    (hg : g.IsSmooth 2)
    {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hu : ∀ α : Fin 4, ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y)
    (hgeod : ∀ y ∈ g.domain, ∀ α : Fin 4, g.congruenceAccel u α y = 0)
    {γ : ℝ → Fin 4 → ℝ}
    (hirrot : ∀ t : ℝ, 0 ≤ t →
      ∀ α β : Fin 4, g.congruenceVorticity u α β (γ t) = 0)
    {κ : ℝ} {T : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hE : ∀ t : ℝ, 0 ≤ t →
      ∀ μ ν : Fin 4, g.einstein μ ν (γ t) = κ ^ 2 * T μ ν (γ t))
    (hsec : ∀ t : ℝ, 0 ≤ t → g.SatisfiesSEC T (γ t))
    (hθ₀ : g.congruenceExpansion u (γ 0) < 0) :
    ¬ g.IsFutureCompleteCongruence u γ ∧
      ∀ T : ℝ, 0 ≤ T →
        (∀ t ∈ Set.Icc 0 T, γ t ∈ g.domain ∧ HasDerivAt γ (u (γ t)) t) →
        T < -3 / g.congruenceExpansion u (γ 0) :=
  ⟨g.timelike_congruence_breakdown_of_sec (m := 3) (by decide) e hg hu hu_unit hgeod
      hirrot hE hsec hθ₀,
   fun _ hT hγ =>
     g.timelike_caustic_bound_of_sec_4d e hg hu hu_unit hgeod hT hγ
       (fun t ht => hirrot t ht.1)
       (fun t ht => hE t ht.1)
       (fun t ht => hsec t ht.1)
       hθ₀⟩

@[deprecated (since := "2026-12-08")]
alias hawking_timelike_incompleteness_of_sec_4d := timelike_congruence_breakdown_of_sec_4d

private theorem neg_three_div_le_of_le {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    -3 / a ≤ -3 / b := by
  have h3 : (3 : ℝ) / (-a) ≤ (3 : ℝ) / (-b) :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (neg_pos.mpr hb) (neg_le_neg hab)
  rw [neg_div, neg_div, ← div_neg, ← div_neg]
  exact h3

/-- **Uniform-slice timelike caustic bound (4D, SEC)**: if `θ(x) ≤ θ_max < 0` everywhere on a
set `S` (an arbitrary set, e.g. an initial slice), then every integral curve `γ` starting in `S`
on `[0, τ]` satisfies `τ < -3 / θ_max`, and in particular no integral curve starting in `S` can
extend smoothly to `τ = -3 / θ_max`. -/
theorem timelike_slice_caustic_bound_4d
    {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    (hg : g.IsSmooth 2)
    {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hu : ∀ α : Fin 4, ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y)
    (hgeod : ∀ y ∈ g.domain, ∀ α : Fin 4, g.congruenceAccel u α y = 0)
    {S : Set (Fin 4 → ℝ)} {θ_max : ℝ} (hθ_max : θ_max < 0)
    (hslice : ∀ x ∈ S, g.congruenceExpansion u x ≤ θ_max)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ → Fin 4 → ℝ}
    (hγ0 : γ 0 ∈ S)
    (hγ : ∀ t ∈ Set.Icc 0 τ, γ t ∈ g.domain ∧ HasDerivAt γ (u (γ t)) t)
    (hirrot : ∀ t ∈ Set.Icc 0 τ,
      ∀ α β : Fin 4, g.congruenceVorticity u α β (γ t) = 0)
    {κ : ℝ} {T : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hE : ∀ t ∈ Set.Icc 0 τ,
      ∀ μ ν : Fin 4, g.einstein μ ν (γ t) = κ ^ 2 * T μ ν (γ t))
    (hsec : ∀ t ∈ Set.Icc 0 τ, g.SatisfiesSEC T (γ t)) :
    τ < -3 / θ_max :=
  lt_of_lt_of_le
    (g.timelike_caustic_bound_of_sec_4d e hg hu hu_unit hgeod hτ hγ hirrot hE hsec
      (lt_of_le_of_lt (hslice (γ 0) hγ0) hθ_max))
    (neg_three_div_le_of_le (hslice (γ 0) hγ0) hθ_max)

@[deprecated (since := "2026-12-08")]
alias hawking_slice_caustic_bound_4d := timelike_slice_caustic_bound_4d

/-! ### 2. Trapped null pairs & null congruence breakdown (NEC, arbitrary `Λ`) -/

/-- A `C^2` nonvanishing, affinely parameterized null geodesic congruence on `g.domain` whose
covariant gradient is symmetric (`∇_β k_α = ∇_α k_β`), i.e. whose metric-dual 1-form `k♭` is
closed. This is STRONGER than hypersurface orthogonality (Frobenius). -/
structure IsTwistFreeAffineNullCongruence (k : (Fin n → ℝ) → (Fin n → ℝ)) : Prop where
  /-- `C^2` regularity of all coordinate components on `g.domain`. -/
  smooth : ∀ α : Fin n, ContDiffOn ℝ 2 (fun y => k y α) g.domain
  /-- Nullity `g_y(k(y), k(y)) = 0` everywhere on `g.domain`. -/
  null : ∀ y ∈ g.domain, g.IsNull y (k y)
  /-- Nonvanishing everywhere on `g.domain`. -/
  nonvanishing : ∀ y ∈ g.domain, k y ≠ 0
  /-- Affinely parameterized geodesic equation `k^ν ∇_ν k^μ = 0` on `g.domain`. -/
  geodesic : ∀ y ∈ g.domain, ∀ μ : Fin n,
    ∑ ν : Fin n, k y ν * g.covDerivVector k ν μ y = 0
  /-- Symmetry `B_{αβ} = B_{βα}` of `B_{αβ} = ∇_β k_α` on `g.domain` (`k♭` closed; stronger than
  hypersurface orthogonality). -/
  twist_free : ∀ y ∈ g.domain, ∀ α β : Fin n,
    ∑ ρ : Fin n, g.val y α ρ * g.covDerivVector k β ρ y =
      ∑ ρ : Fin n, g.val y β ρ * g.covDerivVector k α ρ y

/-- **Trapped null congruence pair**: an ARBITRARY set `S` (not required to be nonempty, inside
the domain, a surface, or spacelike) equipped with two closed-`k♭` affinely parameterized null
geodesic congruences `kPlus`, `kMinus` (not required to be normal to `S`) whose optical expansions
are BOTH strictly negative on `S`, and which are transverse on `S`. No time orientation is
encoded. -/
structure IsTrappedNullPair (S : Set (Fin n → ℝ))
    (kPlus kMinus : (Fin n → ℝ) → (Fin n → ℝ)) : Prop where
  /-- The null congruence `kPlus` is closed-`k♭`, nonvanishing, and affinely geodesic. -/
  kPlus_cong : g.IsTwistFreeAffineNullCongruence kPlus
  /-- The null congruence `kMinus` is closed-`k♭`, nonvanishing, and affinely geodesic. -/
  kMinus_cong : g.IsTwistFreeAffineNullCongruence kMinus
  /-- The two null congruences are transverse (`g(k_+, k_-) < 0`) on `S`, ensuring they are
  distinct, linearly independent null directions (in the same half of the light cone) rather than
  the same field twice. -/
  transverse : ∀ x ∈ S, g.inner x (kPlus x) (kMinus x) < 0
  /-- Negative outgoing optical expansion `θ_+ < 0` on `S`. -/
  thetaPlus_neg : ∀ x ∈ S, g.nullExpansion kPlus x < 0
  /-- Negative incoming optical expansion `θ_- < 0` on `S`. -/
  thetaMinus_neg : ∀ x ∈ S, g.nullExpansion kMinus x < 0

/-- Transversality (`g(k_+, k_-) < 0`) guarantees `kPlus x ≠ kMinus x` at every point of `S`. -/
theorem IsTrappedNullPair.ne {g : MetricField n} {S : Set (Fin n → ℝ)}
    {kPlus kMinus : (Fin n → ℝ) → (Fin n → ℝ)}
    (htrapped : g.IsTrappedNullPair S kPlus kMinus) {x : Fin n → ℝ} (hx : x ∈ S)
    (hx_dom : x ∈ g.domain) :
    kPlus x ≠ kMinus x := by
  intro heq
  have hlt := htrapped.transverse x hx
  rw [heq] at hlt
  have hnull := htrapped.kMinus_cong.null x hx_dom
  exact lt_irrefl (0 : ℝ) (hnull ▸ hlt)

/-- **Null congruence breakdown for a trapped null pair under NEC (general dimension
`n = m + 1 ≥ 3`, arbitrary cosmological constant `Λ ∈ ℝ`)**:
on a `C^2` chart metric with an `OrthonormalCoframe m g (-1)` (`2 ≤ m`) and an `IsTrappedNullPair`
`(kPlus, kMinus)` on `S`, if `G_{μν} + Λ g_{μν} = κ² T_{μν}` with NEC holds along integral curves
`γPlus` of `kPlus` (`γPlus 0 ∈ S`) and `γMinus` of `kMinus` (`γMinus 0 ∈ S`), then NEITHER can be
future-complete (smooth integral curve in `g.domain` for all `t ≥ 0`), and any smooth extensions
on `[0, T₊]` and `[0, T₋]` must satisfy `T₊ < -(m - 1) / θ₊(γPlus 0)` and
`T₋ < -(m - 1) / θ₋(γMinus 0)`. This is the local focusing half of the Penrose argument, not the
Penrose singularity theorem. -/
theorem null_pair_congruence_breakdown_of_nec {m : ℕ} (hm : 2 ≤ m)
    {g : MetricField (m + 1)} (e : OrthonormalCoframe m g (-1))
    (hg : g.IsSmooth 2)
    {S : Set (Fin (m + 1) → ℝ)} {kPlus kMinus : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (htrapped : g.IsTrappedNullPair S kPlus kMinus)
    {γPlus γMinus : ℝ → Fin (m + 1) → ℝ}
    (hγPlus0 : γPlus 0 ∈ S) (hγMinus0 : γMinus 0 ∈ S)
    {Λ κ : ℝ} {T : Fin (m + 1) → Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ}
    (hEPlus : ∀ t : ℝ, 0 ≤ t →
      ∀ μ ν : Fin (m + 1),
        g.einstein μ ν (γPlus t) + Λ * g.val (γPlus t) μ ν = κ ^ 2 * T μ ν (γPlus t))
    (hnecPlus : ∀ t : ℝ, 0 ≤ t → g.SatisfiesNEC T (γPlus t))
    (hEMinus : ∀ t : ℝ, 0 ≤ t →
      ∀ μ ν : Fin (m + 1),
        g.einstein μ ν (γMinus t) + Λ * g.val (γMinus t) μ ν = κ ^ 2 * T μ ν (γMinus t))
    (hnecMinus : ∀ t : ℝ, 0 ≤ t → g.SatisfiesNEC T (γMinus t)) :
    ¬ g.IsFutureCompleteCongruence kPlus γPlus ∧
    ¬ g.IsFutureCompleteCongruence kMinus γMinus ∧
    (∀ TPlus TMinus : ℝ, 0 ≤ TPlus → 0 ≤ TMinus →
      (∀ t ∈ Set.Icc 0 TPlus, γPlus t ∈ g.domain ∧ HasDerivAt γPlus (kPlus (γPlus t)) t) →
      (∀ t ∈ Set.Icc 0 TMinus, γMinus t ∈ g.domain ∧ HasDerivAt γMinus (kMinus (γMinus t)) t) →
      TPlus < -((m : ℝ) - 1) / g.nullExpansion kPlus (γPlus 0) ∧
      TMinus < -((m : ℝ) - 1) / g.nullExpansion kMinus (γMinus 0)) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hθp : g.nullExpansion kPlus (γPlus 0) < 0 := htrapped.thetaPlus_neg (γPlus 0) hγPlus0
  have hθm : g.nullExpansion kMinus (γMinus 0) < 0 := htrapped.thetaMinus_neg (γMinus 0) hγMinus0
  have hboundPlus : ∀ TPlus : ℝ, 0 ≤ TPlus →
      (∀ t ∈ Set.Icc 0 TPlus, γPlus t ∈ g.domain ∧ HasDerivAt γPlus (kPlus (γPlus t)) t) →
      TPlus < -((m : ℝ) - 1) / g.nullExpansion kPlus (γPlus 0) :=
    fun TPlus hTPlus hγ =>
      g.null_caustic_bound_of_nec hm e hg
        htrapped.kPlus_cong.smooth htrapped.kPlus_cong.null htrapped.kPlus_cong.geodesic
        hTPlus hγ
        (fun t ht => htrapped.kPlus_cong.nonvanishing (γPlus t) (hγ t ht).1)
        (fun t ht => htrapped.kPlus_cong.twist_free (γPlus t) (hγ t ht).1)
        (fun t ht => hEPlus t ht.1) (fun t ht => hnecPlus t ht.1) hθp
  have hboundMinus : ∀ TMinus : ℝ, 0 ≤ TMinus →
      (∀ t ∈ Set.Icc 0 TMinus, γMinus t ∈ g.domain ∧ HasDerivAt γMinus (kMinus (γMinus t)) t) →
      TMinus < -((m : ℝ) - 1) / g.nullExpansion kMinus (γMinus 0) :=
    fun TMinus hTMinus hγ =>
      g.null_caustic_bound_of_nec hm e hg
        htrapped.kMinus_cong.smooth htrapped.kMinus_cong.null htrapped.kMinus_cong.geodesic
        hTMinus hγ
        (fun t ht => htrapped.kMinus_cong.nonvanishing (γMinus t) (hγ t ht).1)
        (fun t ht => htrapped.kMinus_cong.twist_free (γMinus t) (hγ t ht).1)
        (fun t ht => hEMinus t ht.1) (fun t ht => hnecMinus t ht.1) hθm
  refine ⟨?_, ?_, fun TPlus TMinus hTp hTm hγp hγm =>
    ⟨hboundPlus TPlus hTp hγp, hboundMinus TMinus hTm hγm⟩⟩
  · intro hcomp
    let τ : ℝ := -((m : ℝ) - 1) / g.nullExpansion kPlus (γPlus 0)
    have hτ : 0 ≤ τ := by
      dsimp [τ]; rw [neg_div]
      exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hm1_pos.le hθp.le)
    exact lt_irrefl τ (hboundPlus τ hτ (fun t ht => hcomp t ht.1))
  · intro hcomp
    let τ : ℝ := -((m : ℝ) - 1) / g.nullExpansion kMinus (γMinus 0)
    have hτ : 0 ≤ τ := by
      dsimp [τ]; rw [neg_div]
      exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hm1_pos.le hθm.le)
    exact lt_irrefl τ (hboundMinus τ hτ (fun t ht => hcomp t ht.1))

@[deprecated (since := "2026-12-08")]
alias penrose_trapped_surface_null_incompleteness := null_pair_congruence_breakdown_of_nec

/-- **Four-dimensional null congruence breakdown for a trapped null pair (NEC, arbitrary `Λ`)**:
under `G_{μν} + Λ g_{μν} = κ² T_{μν}` with NEC, neither field of an `IsTrappedNullPair` can be
future-complete (smooth integral curve in `g.domain` for all `t ≥ 0`), and any smooth intervals
`[0, T₊]`, `[0, T₋]` must satisfy `T₊ < -2 / θ₊(0)` and `T₋ < -2 / θ₋(0)`. Chart-level statement
only; not the Penrose singularity theorem. -/
theorem null_pair_congruence_breakdown_of_nec_4d
    {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    (hg : g.IsSmooth 2)
    {S : Set (Fin 4 → ℝ)} {kPlus kMinus : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (htrapped : g.IsTrappedNullPair S kPlus kMinus)
    {γPlus γMinus : ℝ → Fin 4 → ℝ}
    (hγPlus0 : γPlus 0 ∈ S) (hγMinus0 : γMinus 0 ∈ S)
    {Λ κ : ℝ} {T : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hEPlus : ∀ t : ℝ, 0 ≤ t →
      ∀ μ ν : Fin 4,
        g.einstein μ ν (γPlus t) + Λ * g.val (γPlus t) μ ν = κ ^ 2 * T μ ν (γPlus t))
    (hnecPlus : ∀ t : ℝ, 0 ≤ t → g.SatisfiesNEC T (γPlus t))
    (hEMinus : ∀ t : ℝ, 0 ≤ t →
      ∀ μ ν : Fin 4,
        g.einstein μ ν (γMinus t) + Λ * g.val (γMinus t) μ ν = κ ^ 2 * T μ ν (γMinus t))
    (hnecMinus : ∀ t : ℝ, 0 ≤ t → g.SatisfiesNEC T (γMinus t)) :
    ¬ g.IsFutureCompleteCongruence kPlus γPlus ∧
    ¬ g.IsFutureCompleteCongruence kMinus γMinus ∧
    (∀ TPlus TMinus : ℝ, 0 ≤ TPlus → 0 ≤ TMinus →
      (∀ t ∈ Set.Icc 0 TPlus, γPlus t ∈ g.domain ∧ HasDerivAt γPlus (kPlus (γPlus t)) t) →
      (∀ t ∈ Set.Icc 0 TMinus, γMinus t ∈ g.domain ∧ HasDerivAt γMinus (kMinus (γMinus t)) t) →
      TPlus < -2 / g.nullExpansion kPlus (γPlus 0) ∧
      TMinus < -2 / g.nullExpansion kMinus (γMinus 0)) := by
  have h := g.null_pair_congruence_breakdown_of_nec (m := 3) (by decide) e hg htrapped
    hγPlus0 hγMinus0 hEPlus hnecPlus hEMinus hnecMinus
  refine ⟨h.1, h.2.1, fun TPlus TMinus hTp hTm hγp hγm => ?_⟩
  have hpair := h.2.2 TPlus TMinus hTp hTm hγp hγm
  norm_num at hpair
  exact hpair

@[deprecated (since := "2026-12-08")]
alias penrose_trapped_surface_null_incompleteness_4d := null_pair_congruence_breakdown_of_nec_4d

/-! ### 3. Closed null 1-form criterion for twist-free affine null geodesics -/

/-- On a `C^1` metric `g`, the lowered covariant derivative `B_{αβ} = g_{αρ} ∇_β k^ρ` of a `C^1`
vector field `k` equals `∂_β k_α - ∑ σ, Γ^σ_{βα} k_σ`. -/
theorem velGradLower_eq_partialDeriv_lowerVec {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 1) {k : (Fin n → ℝ) → (Fin n → ℝ)}
    (hk : ∀ α : Fin n, ContDiffOn ℝ 1 (fun y => k y α) g.domain) (α β : Fin n) :
    ∑ ρ : Fin n, g.val x α ρ * g.covDerivVector k β ρ x =
      partialDeriv β (g.lowerVec k α) x -
        ∑ σ : Fin n, g.christoffel σ β α x * g.lowerVec k σ x := by
  have hdk : ∀ γ : Fin n, DifferentiableAt ℝ (fun y => k y γ) x :=
    fun γ => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl (hk γ)
  have hdg : ∀ μ ν : Fin n, DifferentiableAt ℝ (fun y => g.val y μ ν) x :=
    fun μ ν => g.differentiableAt_val hx le_rfl hg μ ν
  have hpd : partialDeriv β (g.lowerVec k α) x =
      (∑ ρ : Fin n, partialDeriv β (fun y => g.val y α ρ) x * k x ρ) +
      (∑ ρ : Fin n, g.val x α ρ * partialDeriv β (fun y => k y ρ) x) := by
    unfold lowerVec
    rw [partialDeriv_sum Finset.univ β (fun ρ _ => (hdg α ρ).fun_mul (hdk ρ))]
    simp_rw [fun ρ => partialDeriv_mul β (hdg α ρ) (hdk ρ), Finset.sum_add_distrib]
  have hmc :
      ∑ ρ : Fin n, partialDeriv β (fun y => g.val y α ρ) x * k x ρ =
        (∑ σ : Fin n, g.christoffel σ β α x * g.lowerVec k σ x) +
        (∑ ρ : Fin n, g.val x α ρ * ∑ σ : Fin n, g.christoffel ρ β σ x * k x σ) := by
    have hsplit : ∀ ρ : Fin n,
        partialDeriv β (fun y => g.val y α ρ) x * k x ρ =
          (∑ σ : Fin n, g.christoffel σ β α x * g.val x σ ρ * k x ρ) +
          (∑ σ : Fin n, g.christoffel σ β ρ x * g.val x α σ * k x ρ) := by
      intro ρ
      have hcompat := g.metric_compatibility hx β α ρ
      have hdg_eq : partialDeriv β (fun y => g.val y α ρ) x =
          (∑ σ : Fin n, g.christoffel σ β α x * g.val x σ ρ) +
          (∑ σ : Fin n, g.christoffel σ β ρ x * g.val x α σ) := by linarith
      rw [hdg_eq]
      simp_rw [add_mul, Finset.sum_mul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ ρ : Fin n, ∑ σ : Fin n, g.christoffel σ β α x * g.val x σ ρ * k x ρ =
        ∑ σ : Fin n, g.christoffel σ β α x * g.lowerVec k σ x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      unfold lowerVec
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    have h2 : ∑ ρ : Fin n, ∑ σ : Fin n, g.christoffel σ β ρ x * g.val x α σ * k x ρ =
        ∑ σ : Fin n, g.val x α σ * ∑ ρ : Fin n, g.christoffel σ β ρ x * k x ρ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    rw [h1, h2]
  have hcov : ∑ ρ : Fin n, g.val x α ρ * g.covDerivVector k β ρ x =
      (∑ ρ : Fin n, g.val x α ρ * partialDeriv β (fun y => k y ρ) x) +
      (∑ ρ : Fin n, g.val x α ρ * ∑ σ : Fin n, g.christoffel ρ β σ x * k x σ) := by
    unfold covDerivVector
    simp_rw [mul_add, Finset.sum_add_distrib]
  linarith

/-- Any `C^1` null vector field whose lowered 1-form `k_α` is closed (`∂_β k_α = ∂_α k_β`) is
automatically twist-free (`B_{αβ} = B_{βα}`) and affinely geodesic (`k^ν ∇_ν k^μ = 0`). -/
theorem twistFree_and_geodesic_of_closed_null {k : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : g.IsSmooth 1)
    (hk : ∀ α : Fin n, ContDiffOn ℝ 1 (fun y => k y α) g.domain)
    (hk_null : ∀ y ∈ g.domain, g.IsNull y (k y))
    (hclosed : ∀ y ∈ g.domain, ∀ α β : Fin n,
      partialDeriv β (g.lowerVec k α) y = partialDeriv α (g.lowerVec k β) y) :
    (∀ y ∈ g.domain, ∀ α β : Fin n,
      ∑ ρ : Fin n, g.val y α ρ * g.covDerivVector k β ρ y =
        ∑ ρ : Fin n, g.val y β ρ * g.covDerivVector k α ρ y) ∧
    (∀ y ∈ g.domain, ∀ μ : Fin n,
      ∑ ν : Fin n, k y ν * g.covDerivVector k ν μ y = 0) := by
  have hsymm : ∀ y ∈ g.domain, ∀ α β : Fin n,
      ∑ ρ : Fin n, g.val y α ρ * g.covDerivVector k β ρ y =
        ∑ ρ : Fin n, g.val y β ρ * g.covDerivVector k α ρ y := by
    intro y hy α β
    rw [g.velGradLower_eq_partialDeriv_lowerVec hy hg hk α β,
        g.velGradLower_eq_partialDeriv_lowerVec hy hg hk β α,
        hclosed y hy α β]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => by rw [g.christoffel_symm hy σ β α]
  refine ⟨hsymm, fun y hy μ => ?_⟩
  calc
    ∑ ν : Fin n, k y ν * g.covDerivVector k ν μ y
      = ∑ ν : Fin n, k y ν * ∑ α : Fin n, g.inv y μ α * g.velGradLower k α ν y := by
          refine Finset.sum_congr rfl fun ν _ => ?_
          congr 1
          exact (g.sum_inv_mul_velGradLower hy k μ ν).symm
    _ = ∑ α : Fin n, g.inv y μ α * ∑ ν : Fin n, k y ν * g.velGradLower k α ν y := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => by ring
    _ = ∑ α : Fin n, g.inv y μ α * ∑ ν : Fin n, k y ν * g.velGradLower k ν α y := by
          refine Finset.sum_congr rfl fun α _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun ν _ => ?_
          congr 1
          exact hsymm y hy α ν
    _ = 0 := by
          refine Finset.sum_eq_zero fun α _ => ?_
          rw [g.sum_k_mul_velGradLower_eq_zero hy hg hk hk_null α, mul_zero]

end MetricField

end PseudoRiemannian
