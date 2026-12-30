import Pythagorean.CommutingPart
import Pythagorean.CentralSystem
import Pythagorean.Rationalize

/-!
# The commuting operator input

The operator family has finite defect and pointwise escape in each of
the three directions. Neither condition is inferred from commutativity.
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {l m : D → H}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A} {r : Param → D}

def Avoids (F : D → AddAut A) (u : ι → Weights) (P : Ultrafilter ι) (r : Param → D) : Prop :=
  ∀ x, x ≠ 0 → ∀ z, Rare u P {p | F (r p) x = z}

structure CommutingOperators (F : D → AddAut A) (u : ι → Weights) (P : Ultrafilter ι) : Prop where
  commute : ∀ q d, Commute (F q) (F d)
  defect : FiniteDefect F
  first : Avoids F u P legOne
  second : Avoids F u P legTwo
  ratio : Avoids F u P legRatio

def operatorEvent (F : D → AddAut A) (x z t : A) : Set Param :=
  {p | F (legOne p) x + F (legTwo p) z + t = 0}

def operatorRange (F : D → AddAut A) (z : A) : Set (SpanQ A) :=
  range fun q => (q.val^2)⁻¹ • embedQ A (F q z)

def Adjusts (l m : D → H) : Prop :=
  ∃ B : Finset H, ∀ q, ∃ b ∈ B, l q = m q * b

def Patch (R : H →* AddAut A) (l : D → H) (x z t : A) : Prop :=
  ∃ m, Adjusts l m ∧ x ∈ commutingPart R m ∧ z ∈ commutingPart R m ∧ t ∈ commutingPart R m

theorem escapes.avoid (he : escapes σ (fun q => σ (l q)) R u P r)
    (hf : Adjusts l m) : Avoids (fun q => R (m q)) u P r := by
  obtain ⟨B,hB⟩ := hf
  intro x hx z
  apply (Rare.finiteUnion (s := B) (E := fun b =>
    {p | ∃ g, σ g = σ (l (r p)) ∧ R g x = R b z}) (fun b _ => he x hx (R b z))).mono
  intro p hp
  obtain ⟨b,hb,h⟩ := hB (r p)
  refine mem_iUnion₂.mpr ⟨b,hb,b*m (r p),?_,?_⟩
  · change σ (b*m (r p)) = σ (l (r p))
    rw [map_mul,h,map_mul,mul_comm]
  · rw [map_mul]
    exact congrArg (R b) hp

theorem Avoids.restrict (he : Avoids (fun q => R (m q)) u P r) (hk : CentralKernel σ R) :
    Avoids (fun q => hk.restrict m (m q)) u P r := by
  intro x hx z
  have hh : x.val ≠ 0 := fun h₀ => hx (Subtype.ext h₀)
  exact (he x.val hh z.val).mono fun _ hp => congrArg Subtype.val hp

theorem CentralSystem.commuting (h : CentralSystem σ R l u P) (hf : Adjusts l m) :
    CommutingOperators (fun q => h.kernel.restrict m (m q)) u P := by
  refine ⟨h.kernel.restrict_commute m,?_,(h.first.avoid hf).restrict h.kernel,
    (h.second.avoid hf).restrict h.kernel,(h.ratio.avoid hf).restrict h.kernel⟩
  obtain ⟨B,hB⟩ := hf
  exact (h.kernel.restrict_kernel m).defect (h.defect.right_change B hB)

theorem Adjusts.survives (h : Adjusts l m) (hs : ¬ Rare u P (exactEvent R l x z t)) :
    ∃ a b : H, ¬ Rare u P (exactEvent R m (R a x) (R b z) t) := by
  obtain ⟨B,hB⟩ := h
  by_contra! hn
  apply hs
  let E := fun a b => exactEvent R m (R a x) (R b z) t
  have hr : Rare u P (⋃ a ∈ B, ⋃ b ∈ B, E a b) :=
    Rare.finiteUnion fun a _ => Rare.finiteUnion fun b _ => hn a b
  apply hr.mono
  intro p hp
  obtain ⟨a,ha,h₁⟩ := hB (legOne p)
  obtain ⟨b,hb,h₂⟩ := hB (legTwo p)
  change R (l (legOne p)) x + R (l (legTwo p)) z + t = 0 at hp
  rw [h₁,h₂,map_mul R _ a,map_mul R _ b] at hp
  exact mem_iUnion₂.mpr ⟨a,ha,mem_iUnion₂.mpr ⟨b,hb,hp⟩⟩

end Pythagorean.Labels
