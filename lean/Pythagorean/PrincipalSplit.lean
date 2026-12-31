import Pythagorean.PrincipalTrial
import Pythagorean.PrincipalLocalOrder
import Pythagorean.PrincipalCyclicRatios

/-!
# Handling the possibly long cyclic part of a local multiplier

There can be many equal-probability local samples, but the part of
the shift outside a single cyclic direction has a bounded range.
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Equiv Set
open scoped Classical

variable {L : Eight → Lattice} {N k B C p b : ℕ} {T : Scheme} {δ η ρ : ℝ}
    {P : Trial L N T k C δ ρ}

structure CyclicData (P : Trial L N T k C δ ρ) (p b B : ℕ) (η : ℝ) where
  g : T.LabelsAt k
  e : Fin C → Eight → ℕ
  few : FewModulo (fun n => T.project k (posNat n.val)) P.residual g B (η/2)
  good : Set (Fin C)
  bad : empirical (@id (Fin C)) goodᶜ ≤ δ/16
  bases : Finset (Eight → T.LabelsAt k)
  size : bases.card ≤ B
  cover : ∀ r ∈ good, ∃ z ∈ bases, P.shift r = augment g (e r) z
  ε : ℝ
  nonneg : 0 ≤ ε
  small : Fintype.card (Perm Four) * ε < (δ/16)/(B+1)
  spread : Dispersed (empirical (@id (Fin C))) good
    (fun r i => (pairedTime (e r) i : ZMod (p^b))) ε

namespace CyclicData

variable (S : CyclicData P p b B η)

def hit (z : Eight → T.LabelsAt k) :=
  {r | r ∈ S.good ∧ augment S.g (S.e r) z ∈ (T.descend k).pass k}

theorem select (hd : 0 < δ) {y : Eight → T.LabelsAt k}
    (hy : δ/8 < empirical (@id (Fin C)) (P.column y)) :
    ∃ z, δ/16/(B+1) ≤ empirical (@id (Fin C)) (S.hit z) := by
  let μ := empirical (@id (Fin C))
  have hs : μ (P.column y \ S.good) ≤ δ/16 :=
    (μ.mono fun _ h => h.2).trans S.bad
  have hh : δ/16 ≤ μ (P.column y ∩ S.good) := by
    change δ/8 < μ (P.column y) at hy
    linarith only [hs,hy,μ.split (P.column y) S.good]
  have hc : P.column y ∩ S.good ⊆ ⋃ z ∈ S.bases, S.hit (z*y) := by
    rintro r ⟨hr,hg⟩
    obtain ⟨z,hz,he⟩ := S.cover r hg
    refine mem_iUnion₂.mpr ⟨z,hz,hg,?_⟩
    have heq : augment S.g (S.e r) (z*y) = P.shift r * y := by
      rw [he]
      funext i
      simp only [augment,Pi.mul_apply,mul_assoc]
    rw [heq]
    exact hr
  obtain ⟨z,_,hz⟩ := μ.select (by positivity : 0 < δ/16) S.size
    (fun z => S.hit (z*y)) (hh.trans (μ.mono hc))
  exact ⟨z*y,hz⟩

theorem period [Fact p.Prime] (ht : T ∈ models (ZMod p)) (hd : 0 < δ)
    {y : Eight → T.LabelsAt k} (hy : δ/8 < empirical (@id (Fin C)) (P.column y)) :
    S.g^(p^b) = 1 := by
  obtain ⟨z,hz⟩ := S.select hd hy
  refine local_order ht (e := S.e) (y := z) S.nonneg ?_ (S.small.trans_le hz) (fun _ h => h.2)
  intro i j hij r
  refine le_trans ((empirical (@id (Fin C))).mono ?_) (S.spread i j hij r)
  exact fun _ hx => ⟨hx.1.1,hx.2⟩

end CyclicData

end Pythagorean.Principal

