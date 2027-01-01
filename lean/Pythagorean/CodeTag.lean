import Pythagorean.CodeVary

/-!
# The type of a name, modulo null sets in the component variable

The coordinates are events modulo almost everywhere equality.
Only the equality test has to be measurable at this stage.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Catalogue

variable (F : Catalogue A P)


abbrev Tag (A : System) (P : Ultrafilter Five) :=
  Components.Order → Germ (ae (A.triple P).law) Prop

def belongs (a : Components.Order) (x : A.X) (c : Name) (d : Three A.X) : Prop :=
  ∀ᵐ z ∂given A P a.i (d,x), F.available a z c

def missing (a : Components.Order) (x : A.X) (c : Name) (d : Three A.X) : Prop :=
  ∀ᵐ z ∂given A P a.i (d,x), ¬ F.available a z c

def settled (x : A.X) (c : Name) : Prop :=
  ∀ a, ∀ᵐ d ∂(A.triple P).law, F.belongs a x c d ∨ F.missing a x c d

def tag (x : A.X) (c : Name) : Tag A P := fun a => ↑(F.belongs a x c)

theorem tag_eq_iff {x x' : A.X} {c c' : Name} :
    F.tag x c = F.tag x' c' ↔
      ∀ a, ∀ᵐ d ∂(A.triple P).law, F.belongs a x c d ↔ F.belongs a x' c' d := by
  constructor
  · intro he a
    have h : F.belongs a x c =ᵐ[(A.triple P).law] F.belongs a x' c' :=
      Germ.coe_eq.mp (congrFun he a)
    exact h.mono fun _ hh => iff_of_eq hh
  intro h
  funext a
  exact Germ.coe_eq.mpr ((h a).mono fun _ hh => propext hh)

theorem not_both {a : Components.Order} {x : A.X} {c : Name} {d : Three A.X}
    (hn : F.missing a x c d) : ¬ F.belongs a x c d :=
  fun h => by
    obtain ⟨_,hx,hy⟩ := (h.and hn).exists
    exact hy hx

variable {Y : Type} [MeasurableSpace Y] {x x' : Y → A.X} {c c' : Y → Name} {d : Y → Three A.X}

theorem belongs_meas (a : Components.Order) (hx : Measurable x) (hc : Measurable c)
    (hd : Measurable d) : MeasurableSet {y | F.belongs a (x y) (c y) (d y)} :=
  ae_meas (ν := fun y => given A P a.i (d y,x y)) ((given A P a.i).measurable.comp (hd.prodMk hx))
    (p := fun y z => F.available a z (c y)) (F.available_meas a measurable_snd (hc.comp measurable_fst))

theorem missing_meas (a : Components.Order) (hx : Measurable x) (hc : Measurable c)
    (hd : Measurable d) : MeasurableSet {y | F.missing a (x y) (c y) (d y)} :=
  ae_meas (ν := fun y => given A P a.i (d y,x y)) ((given A P a.i).measurable.comp (hd.prodMk hx))
    (p := fun y z => ¬ F.available a z (c y))
    (F.available_meas a measurable_snd (hc.comp measurable_fst)).compl

theorem settled_meas (hx : Measurable x) (hc : Measurable c) :
    MeasurableSet {y | F.settled (x y) (c y)} := by
  unfold settled
  refine all_meas fun a => ae_meas (ν := fun _ => (A.triple P).law) measurable_const
    (p := fun y d => F.belongs a (x y) (c y) d ∨ F.missing a (x y) (c y) d) ?_
  exact (F.belongs_meas a (hx.comp measurable_fst) (hc.comp measurable_fst) measurable_snd).union
    (F.missing_meas a (hx.comp measurable_fst) (hc.comp measurable_fst) measurable_snd)

theorem tag_eq_meas (hx : Measurable x) (hc : Measurable c) (hx' : Measurable x')
    (hc' : Measurable c') :
    MeasurableSet {y | F.tag (x y) (c y) = F.tag (x' y) (c' y)} := by
  simp only [F.tag_eq_iff]
  refine all_meas fun a => ae_meas (ν := fun _ => (A.triple P).law) measurable_const
    (p := fun y d => F.belongs a (x y) (c y) d ↔ F.belongs a (x' y) (c' y) d) ?_
  have h₁ := F.belongs_meas a (d := @Prod.snd Y (Three A.X))
    (hx.comp measurable_fst) (hc.comp measurable_fst) measurable_snd
  have h₂ := F.belongs_meas a (d := @Prod.snd Y (Three A.X))
    (hx'.comp measurable_fst) (hc'.comp measurable_fst) measurable_snd
  simp only [iff_iff_implies_and_implies]
  exact (imp_meas h₁ h₂).inter (imp_meas h₂ h₁)

end Catalogue
end Pythagorean.Codes

