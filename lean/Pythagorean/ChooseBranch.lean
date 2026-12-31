import Pythagorean.PolarLimits
import Pythagorean.FiniteChange

/-!
# A canonical local branch up to finitely many multipliers

Choose the multiplier making the relative error smallest.
Every ultrafilter at the local identity sees this error tend to zero.
-/

noncomputable section

namespace Pythagorean.Local

open Set Filter Labels
open scoped Topology

variable {f g : D → ℂˣ}

theorem Limits.normalize (h : Limits f) :
    ∃ g, FiniteChange f g ∧ Tendsto (fun q => (g q:ℂ)) near (𝓝 1) := by
  classical
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨b,hb,_⟩ := h (Ultrafilter.of near) (Ultrafilter.of_le _)
  let e := fun q (d : ℂˣ) => dist (↑(d⁻¹ * f q):ℂ) 1
  choose d hd he using fun q => Finset.exists_min_image hB.toFinset (e q)
    ⟨b,hB.mem_toFinset.mpr hb⟩
  refine ⟨fun q => (d q)⁻¹ * f q,⟨hB.toFinset,fun q => ⟨d q,hd q,(mul_inv_cancel_left _ _).symm⟩⟩,?_⟩
  rw [tendsto_iff_ultrafilter]
  intro U hu
  obtain ⟨a,ha,ht⟩ := h U hu
  have hh := ht.const_mul ((a⁻¹:ℂˣ):ℂ)
  rw [← Units.val_mul,inv_mul_cancel,Units.val_one] at hh
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hh ε hε] with q hq
  exact (he q a (hB.mem_toFinset.mpr ha)).trans_lt hq

theorem law_at_one (hd : FiniteDefect g) (h : Tendsto (fun q => (g q:ℂ)) near (𝓝 1)) :
    ∃ A ∈ near, ∀ x ∈ A, ∀ y ∈ A, x*y ∈ A → g (x*y) = g x * g y := by
  obtain ⟨L,hL⟩ := hd
  let S := Units.val '' (L : Set ℂˣ) \ {(1:ℂ)}
  have hs : IsClosed S := ((L.finite_toSet.image _).sdiff).isClosed
  have h₁ : (1:ℂ) ∈ Sᶜ := fun hh => hh.2 rfl
  let φ := fun p : ℂ × ℂ × ℂ => p.1 / (p.2.1*p.2.2)
  have hc : ContinuousAt φ (1,1,1) :=
    continuousAt_fst.div ((continuousAt_fst.comp continuousAt_snd).mul
      (continuousAt_snd.comp continuousAt_snd)) (by norm_num)
  have hv := hc.preimage_mem_nhds (hs.isOpen_compl.mem_nhds
    (show φ (1,1,1) ∈ Sᶜ by simpa [φ] using h₁))
  rw [nhds_prod_eq,nhds_prod_eq] at hv
  obtain ⟨A,hA,B,hB,hab⟩ := mem_prod_iff.mp hv
  obtain ⟨C,hC,D',hD,hcd⟩ := mem_prod_iff.mp hB
  let Y := {q | (g q:ℂ) ∈ A ∩ (C ∩ D')}
  refine ⟨Y,h (inter_mem hA (inter_mem hC hD)),?_⟩
  intro x hx y hy hm
  obtain ⟨d,hd',he⟩ := hL x y
  have hn : φ (g (x*y),g x,g y) ∈ Sᶜ := hab ⟨hm.1,hcd ⟨hx.2.1,hy.2.2⟩⟩
  have hh : φ (g (x*y),g x,g y) = (d:ℂ) := by
    unfold φ
    rw [he,Units.val_mul,Units.val_mul,mul_div_cancel_left₀ _
      (mul_ne_zero (g x).ne_zero (g y).ne_zero)]
  rw [hh] at hn
  have hu : d = 1 := Units.ext (Classical.byContradiction fun hd => hn ⟨⟨d,hd',rfl⟩,hd⟩)
  rw [he,hu,mul_one]

end Pythagorean.Local

