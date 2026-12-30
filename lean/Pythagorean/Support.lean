import Pythagorean.Action
import Pythagorean.Joining
import Pythagorean.Geometry

/-!
# Passing closed identities through the shape joining

Only rectangular events are passed to a limit. In particular no absolute
continuity of the limit relative to the countable union of sample graphs is
assumed. A countable cover of the complement handles closed relations.
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory TopologicalSpace Filter

variable {V G : Type*} [MeasurableSpace V] {ν : Measure V}

def Action.sample (S : Action ν) (p : Param) (x : V) : Three V :=
  (S.T (posNat p.first) x, S.T (posNat p.second) x, S.T (posNat p.third) x)

def Joining.Supported (J : Joining ν) (S : Action ν) : Prop :=
  ∀ A B C : Set V, MeasurableSet A → MeasurableSet B → MeasurableSet C →
    0 < J.law (A ×ˢ (B ×ˢ C)) → ∃ p : Param, 0 < ν (S.sample p ⁻¹' (A ×ˢ (B ×ˢ C)))

def tripleMap (z : V → G) (t : Three V) : Three G :=
  (z (left t), z (mid t), z (right t))

variable {S : Action ν} {J : Joining ν}
  [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem Joining.Supported.closed_relation (h : J.Supported S)
    {z : V → G} (hz : Measurable z) {R : Set (Three G)} (hR : IsClosed R)
    (hr : ∀ p, ∀ᵐ x ∂ν, tripleMap z (S.sample p x) ∈ R) :
    ∀ᵐ t ∂J.law, tripleMap z t ∈ R := by
  have hb : IsTopologicalBasis {U : Set G | IsOpen U} := isTopologicalBasis_opens
  obtain ⟨s,hs,hc,he⟩ := (hb.prod (hb.prod hb)).exists_countable_biUnion_of_isOpen hR.isOpen_compl
  have hn (U : Set (Three G)) (hu : U ∈ s) : J.law (tripleMap z ⁻¹' U) = 0 := by
    have hd : U ⊆ Rᶜ := by rw [he]; exact fun _ hx => mem_iUnion₂.mpr ⟨U,hu,hx⟩
    obtain ⟨A, ha, _, ⟨B, hb', C, hc', rfl⟩, rfl⟩ := hs hu
    by_contra hne
    change J.law ((z ⁻¹' A) ×ˢ ((z ⁻¹' B) ×ˢ (z ⁻¹' C))) ≠ 0 at hne
    obtain ⟨p,hp⟩ := h _ _ _ (hz (IsOpen.measurableSet ha))
      (hz (IsOpen.measurableSet hb')) (hz (IsOpen.measurableSet hc')) (pos_iff_ne_zero.mpr hne)
    apply hp.ne'
    exact measure_mono_null (fun x hx => hd hx) (ae_iff.mp (hr p))
  rw [ae_iff]
  change J.law (tripleMap z ⁻¹' Rᶜ) = 0
  rw [he, preimage_iUnion₂]
  let _ : Countable s := hc.to_subtype
  have h0 : J.law (⋃ U : s, tripleMap z ⁻¹' U.val) = 0 :=
    measure_iUnion_null fun U => hn U.val U.property
  apply measure_mono_null _ h0
  intro t ht
  obtain ⟨U,hU,ht'⟩ := mem_iUnion₂.mp ht
  exact mem_iUnion.mpr ⟨⟨U,hU⟩,ht'⟩

/-- The square power law on the extension implies the multiplicative
    relation almost surely in the joining. -/
theorem Joining.Supported.phase [CommGroup G] [IsTopologicalGroup G] [T2Space G]
    (h : J.Supported S) {z : V → G} (hz : Measurable z)
    (hpow : ∀ n : ℕ, 0 < n → ∀ᵐ v ∂ν, z (S.T (posNat n) v) = (z v)^(n^2)) :
    ∀ᵐ t ∂J.law, z (left t) * z (mid t) = z (right t) := by
  refine h.closed_relation hz (R := {t | t.1*t.2.1 = t.2.2})
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  filter_upwards [hpow _ p.first_pos, hpow _ p.second_pos, hpow _ p.third_pos]
    with x ha hb hc
  simp only [tripleMap, Action.sample, left, mid, right, ha, hb, hc,
    Reference.phase_sample]

end Pythagorean

