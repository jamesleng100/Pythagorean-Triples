import Pythagorean.ProbeDependence

/-!
# Retaining a previous elimination after adding another row of probes
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter Function

variable {d s : ℕ} {K X : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {E : Set (Probe d s)} {I : Finset (Fin d)}

structure Probed (w : Presentation (Variables d) K η) (E : Set (Probe d s))
    (I : Finset (Fin d)) : Prop where
  main : ∀ u ∈ E, u.main ∈ w.E
  test : ∀ i ∈ I, ∀ u ∈ E, ∀ j, Probe.test i j u ∈ w.E
  slide : ∀ i ∈ I, ∀ u ∈ E, ∀ j, Probe.slide i j u ∈ w.E
  law : ∀ i ∈ I, Determination E (Probe.retained w s i) (sumValue η ∘ Probe.main)

theorem Probed.full (h : Probed w E Finset.univ) : ProbeFamily w E :=
  ⟨h.main,fun u hu i => h.test i (Finset.mem_univ _) u hu,
    fun u hu i => h.slide i (Finset.mem_univ _) u hu,
    fun i => h.law i (Finset.mem_univ _)⟩

structure Agree (i : Fin d) (u v : Probe d s) : Prop where
  N : u.N = v.N
  x : u.x = v.x
  z : u.z = v.z
  a : u.a i = v.a i

namespace Agree

variable {i : Fin d} {u v : Probe d s}

theorem main (h : Agree i u v) : u.main = v.main := by rw [Probe.main,h.N,h.x,h.z]; rfl

theorem test (h : Agree i u v) (j : Fin s) : Probe.test i j u = Probe.test i j v := by
  simp only [Probe.test,h.N,h.x,h.z,h.a]

theorem slide (h : Agree i u v) (j : Fin s) : Probe.slide i j u = Probe.slide i j v := by
  simp only [Probe.slide,h.N,h.x,h.z,h.a]

theorem places (h : Agree i u v) (j : Option (Fin s)) :
    Probe.places i j u = Probe.places i j v := by
  cases j with
  | none => exact h.main
  | some l => exact h.test l

theorem retained (h : Agree i u v) {f : Probe d s → K} (hf : f ∈ Probe.retained w s i) :
    f u = f v := by
  rcases hf with ⟨j,g,_,_,rfl⟩|⟨j,rfl⟩
  · exact congrArg g (h.places j)
  exact congrArg (sumValue η) (h.test j)

end Agree

theorem Probed.transport [Nonempty X] (h : Probed w E I) {A : Set X}
    (π σ : X → Probe d s) (hp : MapsTo π A E) (hm : ∀ x, (π x).main = (σ x).main)
    (ha : ∀ i ∈ I, ∀ x, Agree i (π x) (σ x)) : Probed w (σ '' A) I where
  main := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← hm]
    exact h.main _ (hp hx)
  test := by
    rintro i hi _ ⟨x,hx,rfl⟩ j
    rw [← (ha i hi x).test]
    exact h.test i hi _ (hp hx) _
  slide := by
    rintro i hi _ ⟨x,hx,rfl⟩ j
    rw [← (ha i hi x).slide]
    exact h.slide i hi _ (hp hx) _
  law := by
    intro i hi
    refine Determination.descend (g := sumValue η ∘ Probe.main) (T := Probe.retained w s i)
      (Determination.pull (h.law i hi) π hp) σ (funext fun x => congrArg (sumValue η) (hm x)) ?_
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,hf,funext fun x => (ha i hi x).retained hf⟩

end Pythagorean.Faces

