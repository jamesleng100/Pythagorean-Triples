import Pythagorean.FreeGrid
import Pythagorean.FaceLabels

/-!
# Auxiliary evaluations eliminating one side of a presentation

The same number of probes may be used on every side, by taking an
upper bound for all the lengths. One elimination is a statement
about every subsequent substitution on the common event.
-/

noncomputable section

namespace Pythagorean.Faces

open Filter Set Function

variable {d s : ℕ} {K X : Type} [Field K] {η : D →* Kˣ}
  {w : Presentation (Variables d) K η}

def row (N : ℕ) (x : Tuple (Fin d)) (z : ℤ) : Sample (Variables d) :=
  (N,fun i => i.elim z x)

theorem row_sum (η : D →* Kˣ) (N : ℕ) (x : Tuple (Fin d)) (z : ℤ) :
    sumValue η (row N x z) = atInteger η (z + ∑ i, x i) := by
  simp only [sumValue,row,Fintype.sum_option,Option.elim]

theorem sum_replace (x : Tuple (Fin d)) (i : Fin d) (a : ℤ) :
    ∑ j, update x i a j = (∑ j, x j) + (a - x i) := by
  have he (j) : update x i a j = x j + if j = i then a - x i else 0 := by
    by_cases h : j = i
    · subst j
      simp
    simp [h]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem row_top (f : w.topList) (N : ℕ) (x : Tuple (Fin d)) (z t : ℤ) :
    f.val (row N x z) = f.val (row N x t) := by
  apply w.top_omits f.property N
  rintro (_|j) hj
  · exact (hj rfl).elim
  rfl

structure Probe (d s : ℕ) where
  N : ℕ
  x : Tuple (Fin d)
  z : ℤ
  a : Fin d → Fin s → ℤ

namespace Probe

def main (u : Probe d s) := row u.N u.x u.z

def test (i : Fin d) (j : Fin s) (u : Probe d s) :=
  row u.N (update u.x i (u.a i j)) u.z

def slide (i : Fin d) (j : Fin s) (u : Probe d s) :=
  row u.N u.x (u.z + u.a i j - u.x i)

def places (i : Fin d) (j : Option (Fin s)) : Probe d s → Sample (Variables d) :=
  j.elim main (test i)

def retained (w : Presentation (Variables d) K η) (s : ℕ) (i : Fin d) : Set (Probe d s → K) :=
  {g | ∃ j : Option (Fin s), ∃ f ∈ w.S, ¬ Omits (some i) f ∧ f ∘ places i j = g} ∪
  range (fun j : Fin s => sumValue η ∘ test i j)

end Probe

structure ProbeFamily (w : Presentation (Variables d) K η) (E : Set (Probe d s)) : Prop where
  main : ∀ u ∈ E, u.main ∈ w.E
  test : ∀ u ∈ E, ∀ i j, Probe.test i j u ∈ w.E
  slide : ∀ u ∈ E, ∀ i j, Probe.slide i j u ∈ w.E
  law : ∀ i, Determination E (Probe.retained w s i) (sumValue η ∘ Probe.main)

theorem ProbeFamily.eliminate {E : Set (Probe d s)} (h : ProbeFamily w E) (i : Fin d)
    (Q : Ultrafilter X) (π : X → Probe d s) (he : ∀ᶠ x in (Q : Filter X), π x ∈ E)
    (B : Subfield (Values Q K)) (T : Set (Values Q K))
    (hf : ∀ j f, f ∈ w.S → ¬ Omits (some i) f →
      sampleMap Q (f ∘ Probe.places i j ∘ π) ∈ acl B T)
    (hy : ∀ j, sampleMap Q (sumValue η ∘ Probe.test i j ∘ π) ∈ acl B T) :
    sampleMap Q (sumValue η ∘ Probe.main ∘ π) ∈ acl B T := by
  apply Determination.eval_acl (h.law i) Q π he B T
  rintro _ (⟨j,f,hh,hn,rfl⟩|⟨j,rfl⟩)
  · exact hf j f hh hn
  exact hy j

end Pythagorean.Faces

