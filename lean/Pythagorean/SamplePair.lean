import Pythagorean.BatchDilation
import Pythagorean.ArrayObstruction
import Pythagorean.ClosedSamples
import Pythagorean.PositiveWidth

/-!
# The face assertion from the existence of two compatible samples

The remaining hypotheses concern the construction of the generic
sample. All fields are derived from it inside the argument.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter Layer PrimeScale

variable {d s : ℕ} {X K : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {E : Set (Probe d s)}
    {R : Changes d X}

structure SamplePair (w : Presentation (Variables d) K η) (E : Set (Probe d s))
    (R : Changes d X) (p m : ℕ) where
  Q : Ultrafilter X
  l : ℕ
  n : ℕ
  pos : 0 < l
  lt : l < n
  unit : ¬ p ∣ n
  congruent : l ≡ n [MOD p^m]
  b : X → Backdrop d s w.topList.ncard
  c : X → Backdrop d s w.topList.ncard
  A : Shifts d X
  left : Sampling w E Q R b A
  right : Sampling w E Q R c A
  same : ∀ x, (b x).N = (c x).N ∧ (b x).x = (c x).x
  scale : ∀ v j x, (n : ℤ) * labelArg b (A (l • v)) j x =
    (l : ℤ) * labelArg c (A (n • v)) j x

theorem sample_characteristic (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] (Q : Ultrafilter X) : CharP (Values Q K) p := by
  have he : (p : K) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) K),ZMod.natCast_self,map_zero]
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  have ht : (p : X → K) = 0 := by
    funext x
    exact he
  rw [← map_natCast (sampleMap Q : (X → K) →+* Values Q K),ht,map_zero]

theorem SamplePair.impossible (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [IsAlgClosed K]
    (hd : 0 < d) (hw : Least w) (he : ProbeFamily w E)
    (h : ∀ m, SamplePair w E R p m) : False := by
  let P := Ultrafilter.of (atTop : Filter ℕ)
  let Q := fun m => (h m).Q
  letI : Fintype w.topList := w.top_finite.fintype
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : ∀ m, CharP (Values (Q m) K) p := fun _ => sample_characteristic _ _ _
  letI : ∀ m, IsAlgClosed (Values (Q m) K) := fun _ => sample_algebraically_closed _
  letI : ∀ m, IsAlgClosed (bases Q R K m) :=
    fun m => constants_closed (E := Values (Q m) K) (Generated (Q m) (Missing R K))
  have hr := hw.width_pos hd
  have hj : 0 < Fintype.card w.topList := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact hr
  have ha := array_of_sampling P hw he rfl (fun m => (h m).left) ⟨0,hr⟩
  exact array_obstruction (F := bases Q R K) (P := P) p (Ultrafilter.of_le _) hj ha
    (l := fun m => (h m).l) (n := fun m => (h m).n)
    (fun m => (h m).pos) (fun m => (h m).lt)
    (fun m => (h m).unit) (fun m => (h m).congruent)
    (batch_dilation P ⟨0,hd⟩ hw rfl (fun m => (h m).left) (fun m => (h m).right)
      (fun m => (h m).same) (fun m => (h m).pos.trans (h m).lt)
      (fun m => (h m).pos) (fun m => (h m).scale))

theorem field_of_samples (p : ℕ) [Fact p.Prime]
    (h : ∀ (K : Type) [Field K] [Algebra (ZMod p) K] [IsAlgClosed K] (η : D →* Kˣ),
      Diffuse η → ∀ d : ℕ, 0 < d → ∀ w : Presentation (Variables d) K η, Least w →
      ∃ (s : ℕ) (E : Set (Probe d s)), ProbeFamily w E ∧
        ∃ (X : Type) (R : Changes d X), ∀ m, Nonempty (SamplePair w E R p m)) :
    FieldInput p := by
  apply field_of_no_least
  intro K _ _ _ η hd d hd' w hw
  obtain ⟨s,E,he,X,R,hh⟩ := h K η hd d hd' w hw
  exact SamplePair.impossible p hd' hw he (fun m => (hh m).some)

end Pythagorean.Faces

