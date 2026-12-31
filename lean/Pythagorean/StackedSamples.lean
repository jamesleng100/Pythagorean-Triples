import Pythagorean.FreezeSample

/-!
# Bounds uniform in the choice of the sample

In a stack the first ultrafilter selects the parameters and the second
selects a generic point after they have been chosen. A single equation
over the combined sample has finite length, uniformly on almost all
individual samples.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter Polynomial

variable {M X K : Type} [Field K] {d : ℕ}

def stack (P : Ultrafilter M) (Q : M → Ultrafilter X) : Ultrafilter (M × X) :=
  P.bind fun m => (Q m).map (Prod.mk m)

variable {P : Ultrafilter M} {Q : M → Ultrafilter X}

theorem stack_eventually {p : M × X → Prop} :
    (∀ᶠ u in (stack P Q : Filter (M × X)), p u) ↔
    ∀ᶠ m in (P : Filter M), ∀ᶠ x in (Q m : Filter X), p (m,x) := Iff.rfl

def sectionAt (m : M) (S : Set (M × X → K)) := (fun f => f ∘ Prod.mk m) '' S

omit [Field K] in
theorem CanFreeze.stack {π : M × X → Sample (Variables d)} {S T : Set (M × X → K)}
    (h : ∀ᶠ m in (P : Filter M),
      CanFreeze (Q m) (π ∘ Prod.mk m) (sectionAt m S) (sectionAt m T)) :
    CanFreeze (Faces.stack P Q) π S T := by
  intro A hA
  obtain ⟨m,hm,ha⟩ := (h.and (stack_eventually.mp
    (show ∀ᶠ u in (Faces.stack P Q : Filter (M × X)), u ∈ A from hA))).exists
  obtain ⟨C,ρ,he,hg,hf⟩ := hm (Prod.mk m ⁻¹' A) ha
  exact ⟨C,Prod.mk m ∘ ρ,he,
    fun f h => hg _ ⟨f,h,rfl⟩,fun f h => hf _ ⟨f,h,rfl⟩⟩

def Bounded (B : Subfield K) (x : K) (n : ℕ) :=
  ∃ p : Polynomial B, p ≠ 0 ∧ p.natDegree ≤ n ∧ aeval x p = 0

theorem Bounded.of_sum {n i : ℕ} {B : Subfield K} {x : K} {c : ℕ → K}
    (hi : i < n) (hc : c i ≠ 0) (ht : ∀ j, c j ∈ B)
    (he : (∑ j ∈ Finset.range n, c j * x^j) = 0) : Bounded B x n := by
  let a := fun j => (⟨c j,ht j⟩ : B)
  have ha : a i ≠ 0 := fun h => hc (congrArg Subtype.val h)
  refine ⟨witness n a,witness_nonzero hi ha,witness_degree n a,?_⟩
  rw [aeval_def,eval_witness]
  exact he

theorem Bounded.mono {n b : ℕ} {B : Subfield K} {x : K}
    (h : Bounded B x n) (hn : n ≤ b) : Bounded B x b := by
  obtain ⟨f,hf,hs,he⟩ := h
  exact ⟨f,hf,hs.trans hn,he⟩

theorem bounded_on_stack {S : Set (M × X → K)} {f : M × X → K}
    (H : ∀ m, Subfield (Values (Q m) K))
    (hs : ∀ m t, t ∈ S → sampleMap (Q m) (t ∘ Prod.mk m) ∈ H m)
    (h : IsAlgebraic (Generated (stack P Q) S) (sampleMap (stack P Q) f)) :
    ∃ n, ∀ᶠ m in (P : Filter M), Bounded (H m) (sampleMap (Q m) (f ∘ Prod.mk m)) n := by
  obtain ⟨n,i,a,hi,hv,ha,he⟩ := (algebraic_iff_witness _ _).mp h
  choose c hc hc' using fun j => formula_of_mem (ha j)
  let F := ∑ j ∈ Finset.range n, c j * f^j
  have hf : sampleMap (stack P Q) F = 0 := by
    simp only [F,map_sum,map_mul,map_pow,hc]
    exact he
  have hn : ∀ᶠ x in (stack P Q : Filter (M × X)), c i x ≠ 0 :=
    Ultrafilter.compl_mem_iff_notMem.mpr fun hh =>
      hv ((hc i).symm.trans (zero_at_sample.mpr hh))
  refine ⟨n,?_⟩
  filter_upwards [stack_eventually.mp hn,stack_eventually.mp (zero_at_sample.mp hf)]
    with m hm hh
  apply Bounded.of_sum (c := fun j => sampleMap (Q m) (c j ∘ Prod.mk m)) hi
  · intro hz
    obtain ⟨x,hx,hx'⟩ := (hm.and (zero_at_sample.mp hz)).exists
    exact hx hx'
  · exact fun j => realize_formula (hc' j) (Q m) (Prod.mk m) (H m) (hs m)
  have hu : sampleMap (Q m) (F ∘ Prod.mk m) = 0 := zero_at_sample.mpr hh
  have hw : F ∘ Prod.mk m =
      ∑ j ∈ Finset.range n, (c j ∘ Prod.mk m) * (f ∘ Prod.mk m)^j := by
    funext x
    simp only [F,Function.comp_apply,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
  simpa only [hw,map_sum,map_mul,map_pow] using hu

end Pythagorean.Faces

