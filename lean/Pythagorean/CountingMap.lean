import Pythagorean.CountingLift

/-!
# Bijections of fibres preserve their counting lifts
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Set
open scoped ENNReal

variable {X Y I J : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace I] [MeasurableSpace J] [StandardBorelSpace I] [StandardBorelSpace J]

namespace Enumeration

variable {b : Enumeration X I} {d : Enumeration Y J} {μ : Measure X} {ν : Measure Y}

def readAt (b : Enumeration X I) (x : X) (n : b.fresh x) :
    {i // b.keep x i} := ⟨b.read n x,n.property.1⟩

theorem over_eq {x : X} (hx : b.Full x) (f : X × I → ℝ≥0∞) :
    b.fibreSum f x = ∑' i : {i // b.keep x i}, f (x,i.val) := by
  have hb : Function.Bijective (b.readAt x) := by
    constructor
    · intro n m h
      exact Subtype.ext (b.unique n.property m.property (congrArg Subtype.val h))
    intro i
    obtain ⟨n,hn,he⟩ := b.fresh_cover hx i.property
    exact ⟨⟨n,hn⟩,Subtype.ext he⟩
  let e := Equiv.ofBijective (b.readAt x) hb
  rw [← e.tsum_eq (fun i => f (x,i.val))]
  change b.fibreSum f x = ∑' n : b.fresh x, f (b.graph n x)
  rw [tsum_subtype (b.fresh x) (fun n => f (b.graph n x))]
  apply tsum_congr
  intro n
  by_cases h : n ∈ b.fresh x
  · exact (indicator_of_mem (show x ∈ b.domain n from h) _).trans (indicator_of_mem h _).symm
  exact (indicator_of_notMem (show x ∉ b.domain n from h) _).trans (indicator_of_notMem h _).symm

structure Corresponds (b : Enumeration X I) (d : Enumeration Y J) (x : X) (y : Y) (φ : I → J) : Prop where
  into : ∀ i, b.keep x i → d.keep y (φ i)
  inj : ∀ i i', b.keep x i → b.keep x i' → φ i = φ i' → i = i'
  onto : ∀ j, d.keep y j → ∃ i, b.keep x i ∧ φ i = j

theorem Corresponds.sum {x : X} {y : Y} {φ : I → J} (h : Corresponds b d x y φ)
    (g : J → ℝ≥0∞) :
    (∑' i : {i // b.keep x i}, g (φ i.val)) = ∑' j : {j // d.keep y j}, g j.val := by
  let f : {i // b.keep x i} → {j // d.keep y j} := fun i => ⟨φ i,h.into i i.2⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun i i' he => Subtype.ext (h.inj _ _ i.2 i'.2 (congrArg Subtype.val he))
    intro j
    obtain ⟨i,hi,he⟩ := h.onto _ j.2
    exact ⟨⟨i,hi⟩,Subtype.ext he⟩
  exact (Equiv.ofBijective f hf).tsum_eq (fun j => g j.val)

theorem lift_map {π : X → Y} (hp : MeasurePreserving π μ ν)
    {φ : X → I → J} (hm : Measurable (Function.uncurry φ))
    (hb : ∀ᵐ x ∂μ, b.Full x) (hd : ∀ᵐ y ∂ν, d.Full y)
    (he : ∀ᵐ x ∂μ, Corresponds b d x (π x) (φ x)) :
    MeasurePreserving (fun p => (π p.1,φ p.1 p.2)) (b.lift μ) (d.lift ν) := by
  let u (p : X × I) := (π p.1,φ p.1 p.2)
  have hu : Measurable u := (hp.measurable.comp measurable_fst).prodMk hm
  refine ⟨hu,Measure.ext fun S hS => ?_⟩
  let f : Y × J → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_one.indicator hS
  rw [← lintegral_indicator_one hS,← lintegral_indicator_one (μ := d.lift ν) hS,
    lintegral_map hf hu]
  change (∫⁻ p, (f ∘ u) p ∂b.lift μ) = ∫⁻ p, f p ∂d.lift ν
  rw [b.lintegral_lift (hf.comp hu),d.lintegral_lift hf,← hp.map_eq,
    lintegral_map (d.over_meas hf) hp.measurable]
  apply lintegral_congr_ae
  filter_upwards [hb,hp.quasiMeasurePreserving.ae hd,he] with x hx hy ht
  rw [over_eq hx,over_eq hy]
  exact ht.sum (fun j => f (π x,j))

theorem lift_preserving {π : X → Y} (hp : MeasurePreserving π μ ν) {φ : I → J}
    (hm : Measurable φ) (hb : ∀ᵐ x ∂μ, b.Full x) (hd : ∀ᵐ y ∂ν, d.Full y)
    (he : ∀ᵐ x ∂μ, Corresponds b d x (π x) φ) :
    MeasurePreserving (Prod.map π φ) (b.lift μ) (d.lift ν) :=
  lift_map hp (φ := fun _ => φ) (hm.comp measurable_snd) hb hd he

end Enumeration
end Pythagorean

