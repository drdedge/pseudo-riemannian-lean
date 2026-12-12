import PseudoRiemannian.Basic.Christoffel
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue

/-! # Parallel metric on the axis of a tube chart -/

namespace PseudoRiemannian.Penrose

open Set

/-- Vanishing connection coefficients on the parameter axis force the
metric itself to be constant along that axis, by metric compatibility. -/
theorem constant_metric_axis {J : Set ℝ} (h : MetricField 4) (hj : Convex ℝ J)
    (hd : ∀ t ∈ J, Pi.single 0 t ∈ h.domain) (hc : h.IsSmooth 1)
    (hΓ : ∀ t ∈ J, ∀ i j k, h.christoffel i j k (Pi.single 0 t) = 0)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    h.val (Pi.single 0 t) = h.val (Pi.single 0 s) := by
  ext i j
  let g := fun y => h.val y i j
  let f := fun r : ℝ => g (Pi.single 0 r)
  have hzero (r : ℝ) (hr : r ∈ J) : HasDerivAt f 0 r := by
    have hm : partialDeriv 0 g (Pi.single 0 r) = 0 := by
      simpa [g, hΓ r hr] using h.metric_compatibility (hd r hr) 0 i j
    have hdiff : DifferentiableAt ℝ g (Pi.single 0 r) :=
      ((hc i j).contDiffAt (h.isOpen_domain.mem_nhds (hd r hr))).differentiableAt one_ne_zero
    have hp := hdiff.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_single (0 : Fin 4) r)
    change HasDerivAt f (partialDeriv 0 g (Pi.single 0 r)) r at hp
    rw [hm] at hp
    exact hp
  have hb := hj.norm_image_sub_le_of_norm_deriv_le (f := f) (C := 0)
    (fun r hr => (hzero r hr).differentiableAt)
    (fun r hr => by rw [(hzero r hr).deriv, norm_zero]) hs ht
  rw [zero_mul] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

end PseudoRiemannian.Penrose
