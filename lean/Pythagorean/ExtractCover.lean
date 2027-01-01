import Pythagorean.FramePaired
import Pythagorean.ExtractRetain

/-!
# Packaging a countable cover of common names and the paired transports
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

open Lines Extraction
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable [Nonempty A.X]

structure Section (A : System) where
  name : A.X → Name
  meas : Measurable[A.U,inferInstance] name
  S : Set A.X
  known : MeasurableSet[A.U] S

namespace Section

variable (s : Section A)

def piece : Piece A.μ A.closed.1 where
  φ := fun x => decode (s.name x) x
  meas := compose_two (decode (X := A.X)) (decode_meas A.X) (s.meas.mono A.closed.1 le_rfl)
    measurable_id
  S := s.S
  known := s.known

theorem known_line : ∀ᵐ x ∂A.μ, s.piece.line x = vector (state A x) (s.name x) := by
  filter_upwards [Components.known (μ := A.μ) A.closed.1 s.meas] with x hx
  apply Lp.ext
  filter_upwards [circ_apply (μ := state A x) s.piece.meas,vector_ae (state A x) (s.name x),hx]
    with y hy ht hv
  rw [hy,ht]
  exact congrArg (fun c => raw c y) hv

end Section

namespace Kind

structure Cover (k : Kind A P) where
  I : Type
  [count : Countable I]
  s : I → Section A
  sound : ∀ᵐ x ∂A.μ, ∀ i, x ∈ (s i).S → k.present x ((s i).name x)
  full : ∀ᵐ x ∂A.μ, ∀ c, k.present x c → ∃ i, x ∈ (s i).S ∧ (s i).name x = c
  paired : ∀ i j, ∃ t : Lines.Transport A, ∀ᵐ x ∂A.μ,
    (x ∈ (s i).S → ∃ z : t.A, UnitMultiple ((s i).piece.line x) (circ (state A x) (t.line.entry z))) ∧
    (x ∈ (s j).S → ∃ z : t.A, UnitMultiple ((s j).piece.line x) (circ (state A x) (t.line.entry z)))

attribute [instance] Cover.count

theorem cover_exists (k : Kind A P) (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) : Nonempty (Cover k) := by
  obtain ⟨I,hi,ψ,b,d,⟨h⟩⟩ := k.anchored hs hp hc
  letI := hi
  let s : I × D → Section A := fun j => ⟨fun x => d.f x j.1,d.meas _,h.region j,h.region_meas j⟩
  refine ⟨{ I := I × D, s := s, sound := ?_, full := ?_, paired := ?_ }⟩
  · exact d.charts.mono fun x hx i _ => hx.into i.1
  · filter_upwards [d.charts,h.cover_all] with x hx ht c hv
    obtain ⟨i,rfl⟩ := hx.onto c hv
    obtain ⟨q,hq⟩ := ht i
    exact ⟨(i,q),hq,rfl⟩
  intro i j
  obtain ⟨t,ht⟩ := h.paired (fun c => if c then j else i)
  refine ⟨t,?_⟩
  filter_upwards [ht,(s i).known_line,(s j).known_line] with x hx hh he
  rw [hh,he]
  exact ⟨hx false,hx true⟩

end Kind

structure Library (A : System) [Nonempty A.X] (P : Ultrafilter Five) where
  F : Catalogue A P
  L : ℕ → A.X → Name
  lists : F.Lists L
  covers : ∀ τ : F.types L, Kind.Cover (⟨F,L,lists,τ.val,τ.property⟩ : Kind A P)

theorem library_exists (A : System) [Nonempty A.X] (hs : Cube.Structure)
    (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) : Nonempty (Library A P) := by
  obtain ⟨F⟩ := catalogue_exists A hs hp
  obtain ⟨L,hL⟩ := F.list_common hs hp hc
  exact ⟨F,L,hL,fun τ => Classical.choice (Kind.cover_exists _ hs hp hc)⟩

end Pythagorean.Codes

