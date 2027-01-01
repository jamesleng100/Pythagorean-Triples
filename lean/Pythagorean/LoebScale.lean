import Pythagorean.CubeStructure

/-!
# Prime cycles tending to infinity and countable saturation
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Set MeasureTheory Sieve Concentration
open scoped Topology ENNReal ComplexConjugate

structure Scale where
  U : Ultrafilter ℕ
  free : (U : Filter ℕ) ≤ atTop
  M : ℕ → ℕ
  prime : ∀ i, (M i).Prime
  grows : Tendsto M U atTop

namespace Scale

variable (S : Scale)

theorem large (m : ℕ) : ∀ᶠ i in S.U, m ≤ i := S.free (eventually_ge_atTop m)

abbrev G (i : ℕ) := ZMod (S.M i)

instance primeAt (i : ℕ) : Fact (S.M i).Prime := ⟨S.prime i⟩

structure Point where
  val : (i : ℕ) → S.G i

instance : CoeFun S.Point (fun _ => (i : ℕ) → S.G i) := ⟨Point.val⟩

def coord : S.Point ≃ ((i : ℕ) → S.G i) := ⟨Point.val,Point.mk,fun _ => rfl,fun _ => rfl⟩

instance : CommRing S.Point := S.coord.commRing

variable {S} {X : ℕ → Type}

theorem simultaneous (p : ℕ → (i : ℕ) → X i → Prop)
    (h : ∀ m, ∀ᶠ i in S.U, ∃ x : X i, ∀ k < m, p k i x)
    [∀ i, Nonempty (X i)] :
    ∃ x : (i : ℕ) → X i, ∀ k, ∀ᶠ i in S.U, p k i (x i) := by
  classical
  let q (i n : ℕ) := ∃ x : X i, ∀ k < n, p k i x
  let d i := Nat.findGreatest (q i) i
  have hg (i : ℕ) : q i (d i) :=
    Nat.findGreatest_spec (P := q i) (Nat.zero_le i) ⟨Classical.arbitrary _,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  unfold q at hg
  choose x hx using hg
  refine ⟨x,fun k => ?_⟩
  filter_upwards [h (k+1),S.large (k+1)] with i hi ht
  exact hx i k (Nat.le_findGreatest (P := q i) ht hi)

theorem diagonal (f : ℕ → (i : ℕ) → X i) (p : ℕ → (i : ℕ) → X i → Prop)
    (h : ∀ k m, k < m → ∀ᶠ i in S.U, p k i (f m i)) :
    ∃ x : (i : ℕ) → X i, ∀ k, ∀ᶠ i in S.U, p k i (x i) := by
  letI (i : ℕ) : Nonempty (X i) := ⟨f 0 i⟩
  apply simultaneous
  intro m
  have he : ∀ᶠ i in S.U, ∀ k : Fin m, p k.val i (f m i) :=
    eventually_all.mpr fun k => h k m k.isLt
  exact he.mono fun i hi => ⟨_,fun k hk => hi ⟨k,hk⟩⟩

end Scale
end Pythagorean.Cube

