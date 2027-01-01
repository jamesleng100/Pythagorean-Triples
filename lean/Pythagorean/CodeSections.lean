import Pythagorean.CodeEvents

/-!
# Reading the type description on the original weighted joining
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Catalogue

variable (F : Catalogue A P)


open scoped ProbabilityTheory

theorem active_invariant (τ : Tag A P) :
    MeasurableSet[invariants (Components.action A P)] {d | F.active τ d} := by
  let S := {y | F.carries τ y}
  have he : {d | F.active τ d} = {d | (column A P d).real S ≠ 0} := by
    ext d
    simp only [Set.mem_setOf_eq,active,ae_iff,not_not,ne_eq,S]
    rw [measureReal_eq_zero_iff]
  rw [he]
  have hm : Measurable[invariants (Components.action A P),inferInstance]
      (fun d => (column A P d).real S) :=
    mass_meas (invariants_le (Components.action A P)) (F.carries_meas τ)
  exact (measurableSet_eq_fun hm measurable_const).compl

theorem active_transport (hs : Cube.Structure) (τ : Tag A P) (q : D) :
    ∀ᵐ y ∂(A.triple P).law, F.active τ ((Components.action A P).T q y) ↔ F.active τ y := by
  filter_upwards [invariant_ae hs (F.active_invariant τ) q] with y hy
  exact iff_of_eq hy

def layer (τ : Tag A P) (x : A.X) (c : Name) : Prop := F.common x c ∧ F.tag x c = τ

theorem layer_meas {Y : Type} [MeasurableSpace Y] {x : Y → A.X} {c : Y → Name}
    (τ : Tag A P) (hx : Measurable x) (hc : Measurable c) :
    MeasurableSet {y | F.layer τ (x y) (c y)} :=
  (F.common_meas hx hc).inter (F.tag_single hx hc τ)

variable {L : ℕ → A.X → Name} {τ : Tag A P}

theorem on_section (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) (hl : F.Lists L) (hτ : τ ∈ F.types L) (a : Components.Order)
    {g : A.X → Name} (hg : Measurable g) :
    ∀ᵐ z ∂(A.triple P).law, F.layer τ (a.i.view z) (g (a.i.view z)) →
      (F.available a z (g (a.i.view z)) ↔ F.active τ z) := by
  let p (z : Three A.X) := F.layer τ (a.i.view z) (g (a.i.view z)) →
    (F.available a z (g (a.i.view z)) ↔ F.active τ z)
  have hm : MeasurableSet {z | p z} := by
    unfold p
    refine imp_meas (F.layer_meas τ (view_meas a.i) (hg.comp (view_meas a.i))) ?_
    have he := F.available_meas a measurable_id (hg.comp (view_meas a.i))
    simp only [iff_iff_implies_and_implies]
    exact (imp_meas he (F.active_meas τ)).inter (imp_meas (F.active_meas τ) he)
  have he : ∀ᵐ d ∂(A.triple P).law, ∀ᵐ z ∂column A P d, p z := by
    filter_upwards [F.membership hs hp hc hl hτ a,
      same_kernel (μ := (A.triple P).law) (invariants_le (Components.action A P))] with d hd ht
    filter_upwards [hd,ht] with z hz hy h
    change column A P z = column A P d at hy
    unfold active
    rw [hy]
    exact hz _ h.1 h.2
  have ht := Measure.ae_comp_of_ae_ae (κ := column A P) hm he
  rwa [show column A P ∘ₘ (A.triple P).law = (A.triple P).law from
    stationary (invariants_le (Components.action A P))] at ht

theorem at_joining (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) (hl : F.Lists L) (hτ : τ ∈ F.types L) :
    ∀ᵐ z ∂(A.triple P).law, ∀ a, F.memberTest τ a z (F.active τ z) := by
  have hh (a : Components.Order) (n : ℕ) :=
    F.on_section hs hp hc hl hτ a ((hl.1 n).mono A.closed.1 le_rfl)
  refine ae_all_iff.mpr fun a => ?_
  filter_upwards [ae_all_iff.mpr (hh a),(a.i.marginal (A.triple P)).quasiMeasurePreserving.ae hl.2]
    with z hz ht c h₁ h₂
  obtain ⟨n,hn⟩ := ht c h₁
  subst c
  exact hz n ⟨h₁,h₂⟩

end Catalogue
end Pythagorean.Codes

