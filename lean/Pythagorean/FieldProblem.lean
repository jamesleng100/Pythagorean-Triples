import Pythagorean.OperatorLift
import Pythagorean.PairModule
import Pythagorean.Primary

/-!
# Reduction of the commuting inputs to a single characteristic

On an elementary abelian p-group all additive automorphisms are
linear over the prime field. On a rational vector space they are
rational linear. No scalar extension to an algebraic closure is used.
-/

noncomputable section

namespace Pythagorean.Labels

open Set

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}

def PrimeFieldProblem (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Countable A] (p : ℕ), p.Prime → (∀ a : A, p • a = 0) →
    ∀ F : D → AddAut A, CommutingOperators F u P →
      ∀ x z t, z ≠ 0 → Rare u P (operatorEvent F x z t)

def RationalFieldProblem (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Countable V] [Module ℚ V] (F : D → AddAut V),
    CommutingOperators F u P → ∀ x z t, z ≠ 0 → (¬ Rare u P (operatorEvent F x z t)) →
      (range fun q : D => (q.val^2)⁻¹ • F q z).Finite

theorem restrict_killed {A : Type} [AddCommGroup A] (F : D → AddAut A) (p : ℕ) :
    Restricts F (killed p A) := by
  have h (f : AddAut A) (v : A) (hv : v ∈ killed p A) : f v ∈ killed p A := by
    change p • f v = 0
    rw [← map_nsmul,show p • v = 0 from hv,map_zero]
  exact ⟨fun q => h (F q),fun q => h (F q).symm⟩

theorem OperatorPrime.of_field (h : PrimeFieldProblem u P) : OperatorPrime u P := by
  intro A _ _ F hc p hp x z t hz h₁ h₂ h₃
  by_contra hs
  let k := restrict_killed F p
  apply k.survives (x := x) (z := z) (t := t) h₁ h₂ h₃ hs
  exact h (A := killed p A) p hp (fun v => Subtype.ext v.2) k.op (k.commuting hc)
    _ _ _ (fun he => hz (congrArg Subtype.val he))

variable {A : Type} [AddCommGroup A] {F : D → AddAut A} {x z t : A}

theorem CommutingOperators.restrict_pair (hc : CommutingOperators F u P) (x z : A) :
    Restricts F (pairModule F x z) :=
  ⟨fun q _ hv => (hc.intertwines q).pair hv,
    fun q _ hv => (hc.intertwines_inverse q).pair hv⟩

theorem Active.embed_pair [Countable A] (hs : Active F u P x z t)
    (hc : CommutingOperators F u P) (hop : OperatorPrime u P) :
    Function.Injective (embedQ (pairModule F x z)) := by
  intro a b he
  obtain ⟨n,hn,ha⟩ := embedQ_eq he
  have h : n • (a-b).val = 0 := congrArg Subtype.val ha
  exact sub_eq_zero.mp (Subtype.ext (hs.pair_free hc hop (a-b).property hn h))

theorem OperatorRational.of_field (hop : OperatorPrime u P) (h : RationalFieldProblem u P) :
    OperatorRational u P := by
  intro A _ _ F hc x z t hs hn
  let M := pairModule F x z
  let k := hc.restrict_pair x z
  have hi : Function.Injective (embedQ M) := Active.embed_pair hs hc hop
  let a : M := ⟨x,(show operatorCyclic F x ≤ M from le_sup_left) (operatorCyclic.self F x)⟩
  let b : M := ⟨z,(show operatorCyclic F z ≤ M from le_sup_right) (operatorCyclic.self F z)⟩
  let c : M := ⟨t,Active.third_mem hs hc⟩
  have hs' : ¬ Rare u P (operatorEvent k.op a b c) :=
    k.survives (x := x) (z := z) (t := t) a.2 b.2 c.2 hs
  have hb : embedQ M b ≠ 0 := by
    intro he
    have he' : b = 0 := hi (he.trans (map_zero _).symm)
    have hz : z = 0 := congrArg Subtype.val he'
    exact (hn 1 Nat.zero_lt_one).2.1 (by rw [one_smul,hz])
  let _ : Countable (SpanQ M) := spanQ_countable M
  have hf := h _ ((k.commuting hc).rational hi) _ _ _ hb (rational_survives hs')
  apply (hf.image (subQ M)).subset
  rintro _ ⟨q,rfl⟩
  refine ⟨_,⟨q,rfl⟩,?_⟩
  rw [map_smul,autQ_embed,subQ_embed]
  rfl

end Pythagorean.Labels
