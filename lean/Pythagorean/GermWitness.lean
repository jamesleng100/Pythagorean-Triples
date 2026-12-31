import Pythagorean.ScalarWitness
import Pythagorean.FacePullback

/-!
# A dependence on functions of a common projection is single-valued at the sample

An algebraic equation leaves a bounded list of possible values.
The ultrafilter chooses one entry of this list.
-/

noncomputable section

namespace Pythagorean.Faces

open Polynomial Filter Finset

variable {I K X : Type} [Field K] {P : Ultrafilter (Sample I)}
  {B : Subfield (Fiber P K)} {π : Sample I → X}

theorem germ_witness {f : Sample I → K} (h : IsAlgebraic B (read P f))
    (hh : B ≤ fromCoordinate P K π) :
    ∃ (n : ℕ) (c : X → ℕ → K), ∀ᶠ u in (P : Filter (Sample I)),
      witness n (c (π u)) ≠ 0 ∧ (witness n (c (π u))).IsRoot (f u) := by
  obtain ⟨n,i,a,hi,hv,ha,he⟩ := (algebraic_iff_witness B _).mp h
  have ht (j : ℕ) : ∃ b : X → K, read P (b ∘ π) = a j := hh (ha j)
  choose b hb using ht
  let c := fun x j => b j x
  have hn : ∀ᶠ u in (P : Filter (Sample I)), b i (π u) ≠ 0 := by
    apply Ultrafilter.compl_mem_iff_notMem.mpr
    intro hm
    exact hv ((hb i).symm.trans ((read_eq.mpr
      (show b i ∘ π =ᶠ[(P : Filter (Sample I))] (0 : Sample I → K) from hm)).trans (map_zero _)))
  have hr : read P (∑ j ∈ range n, (b j ∘ π) * f^j) = read P (0 : Sample I → K) := by
    rw [map_zero,map_sum]
    simp only [map_mul,map_pow,hb]
    exact he
  refine ⟨n,c,?_⟩
  filter_upwards [hn,read_eq.mp hr] with u hu hu'
  refine ⟨witness_nonzero (c := c (π u)) hi hu,?_⟩
  change (witness n (c (π u))).eval (f u) = 0
  rw [eval,eval_witness]
  simpa only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,Pi.zero_apply,c,
    RingHom.id_apply] using hu'

theorem enumerate_roots (n : ℕ) (c : ℕ → K) :
    ∃ g : Fin n → K, ∀ x, witness n c ≠ 0 → (witness n c).IsRoot x → ∃ i, g i = x := by
  classical
  let p := witness n c
  let s := p.roots.toFinset
  have hs : Fintype.card ↥s ≤ n := by
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' p).trans (witness_degree n c))
  let e := (Fintype.equivFin ↥s).toEmbedding.trans (Fin.castLEEmb hs)
  refine ⟨Function.extend e (fun a : s => a.val) (fun _ => 0),?_⟩
  intro x hp hx
  let a : s := ⟨x,Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx)⟩
  exact ⟨e a,e.injective.extend_apply (fun a : s => a.val) (fun _ => (0:K)) a⟩

theorem coordinate_closed {y : Fiber P K} (h : IsAlgebraic B y)
    (hh : B ≤ fromCoordinate P K π) : y ∈ fromCoordinate P K π := by
  obtain ⟨f,rfl⟩ := read_surjective P y
  obtain ⟨n,c,hc⟩ := germ_witness h hh
  choose g hg using fun x => enumerate_roots n (c x)
  have he : ∀ᶠ u in (P : Filter (Sample I)), ∃ i, g (π u) i = f u :=
    hc.mono fun u hu => hg _ _ hu.1 hu.2
  obtain ⟨i,hi⟩ := P.eventually_exists_iff.mp he
  exact ⟨fun x => g x i,read_eq.mpr hi⟩

end Pythagorean.Faces

