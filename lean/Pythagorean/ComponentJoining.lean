import Pythagorean.ComponentErgodic
import Pythagorean.ComponentRefine
import Pythagorean.SatingFields

/-!
# The two extensions from a typical ergodic component of the joining

The first uses the kernel base. The second adjoins another whole
coordinate and closes under relative approximation. The underlying
component measure and its action are unchanged.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory Filter Set Relative Joint Successive Sieve Sating

variable (A : System) (P : Ultrafilter Five)

abbrev action := (A.lim P).action
abbrev column := component (action A P)
abbrev fibre := conditional (A.triple P).law (A.Q_le P)
abbrev parameter (x : Three A.X) := fixed (column A P x) (fibre A P)

theorem Q_closed : Family.ClosedFactor (action A P) secondFamily (A.Q P) :=
  Family.over_closed (box_le A.closed.1) _ _

theorem slot_meas (i : Position) : Measurable[A.Q P,A.U] (i.view (X := A.X)) :=
  (view_boxes A.U i).mono Family.le_over le_rfl

structure Good (x : Three A.X) : Prop where
  mp : ∀ q, MeasurePreserving ((action A P).T q) (column A P x) (column A P x)
  erg : Invariant.JointlyErgodic (action A P).T (column A P x)
  closed : Family.ClosedFactor (onComponent (action A P) x mp) secondFamily (parameter A P x)
  marginal : ∀ i : Position, MeasurePreserving i.view (column A P x) A.μ
  base : ∀ i : Position, Measurable[parameter A P x,A.U] i.view
  law : ∀ i j : Position, i ≠ j →
    PreservesLaw (column A P x) A.μ i.view (joint (parameter A P x) A.m j.view) A.U

variable {P}

theorem good_components (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) :
    ∀ᵐ x ∂(A.triple P).law, Good A P x := by
  let T := action A P
  have hi := invariants_le T
  have hc := Q_closed A P
  have hle := invariant_le hs hc
  have hp' (i : Position) := project_to_ergodic hs A.ergodic (i.marginal (A.triple P))
    (i.equivariant (A.lim P))
  have hj (i j : Position) : ∀ᵐ x ∂(A.triple P).law, i ≠ j →
      MeasurePreserving i.view (column A P x) A.μ →
      PreservesLaw (column A P x) A.μ i.view (joint (parameter A P x) A.m j.view) A.U := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hh => (hh h).elim
    have hz := (A.lim P).coordinate_enlarged hp hs A.closed h
    exact (refine_component T (A.Q_le P) hle A.closed.1 (i.marginal _)
      (slot_meas A P i) (j.marginal (A.triple P)).measurable hz).mono fun _ hh _ => hh
  have hm (i : Position) : ∀ᵐ x ∂(A.triple P).law,
      MeasurePreserving i.view (column A P x) A.μ →
        Measurable[parameter A P x,A.U] i.view := by
    obtain ⟨j,hj⟩ : ∃ j : Position, i ≠ j := by
      cases i
      · exact ⟨.second,by decide⟩
      · exact ⟨.first,by decide⟩
      · exact ⟨.first,by decide⟩
    have hz := ((A.lim P).coordinate_enlarged hp hs A.closed hj).restrict_base (base_le _ _ _)
    have h := project_kernel (A.Q_le P) A.closed.1 (i.marginal _) (slot_meas A P i) hz
    exact (passes hi h).mono fun _ hh mp => measurable_fixed A.closed.1 mp hh
  filter_upwards [preserving hs T,ergodic hs T,closed_components hs hc hi hle,
    ae_all_iff.mpr hp',ae_all_iff.mpr hm,ae_all_iff.mpr fun i => ae_all_iff.mpr (hj i)]
    with x hx h₁ h₂ h₃ h₄ h₅
  exact ⟨hx,h₁,h₂ _ rfl,h₃,fun i => h₄ i (h₃ i),fun i j h => h₅ i j h (h₃ i)⟩

variable {A} {x : Three A.X} (h : Good A P x)

abbrev Good.system : System where
  X := Three A.X
  U := parameter A P x
  μ := column A P x
  T := onComponent (action A P) x h.mp
  ergodic := h.erg
  closed := h.closed

abbrev Good.project (i : Position) : Factor A h.system where
  π := i.view
  mp := h.marginal i
  eqv := i.equivariant (A.lim P)
  base := h.base i
  law := by
    obtain ⟨j,hj⟩ : ∃ j : Position, i ≠ j := by
      cases i
      · exact ⟨.second,by decide⟩
      · exact ⟨.first,by decide⟩
      · exact ⟨.first,by decide⟩
    exact (h.law i j hj).restrict_base (base_le _ _ _)

def Good.withSlot (j : Position) : System :=
  { h.system with
    U := Family.above h.system.T secondFamily (joint h.system.U A.m j.view)
    closed := Family.over_closed (joint_le h.closed.1 le_rfl (h.marginal j).measurable) _ _ }

def Good.projectWith (hs : Cube.Structure) {i j : Position} (hij : i ≠ j) :
    Factor A (h.withSlot j) where
  π := i.view
  mp := h.marginal i
  eqv := i.equivariant (A.lim P)
  base := (h.base i).mono ((base_le _ _ _).trans Family.le_over) le_rfl
  law := (h.law i j hij).enlarge A.closed (second_scalar hs.scalar_cancellation)
    (h.marginal i) (fun q => Eventually.of_forall (i.equivariant (A.lim P) q))
    (joint_le h.closed.1 le_rfl (h.marginal j).measurable)
    (action_joint h.closed.2.1 (j.equivariant (A.lim P)))

end Pythagorean.Components

