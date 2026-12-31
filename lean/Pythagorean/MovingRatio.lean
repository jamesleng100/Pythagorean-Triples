import Pythagorean.BoundedMatches

/-!
# A moving translate of a Bohr return

All possible errors are chosen from one finite set. Only the
images in the selected compact group have to converge.
-/

noncomputable section

namespace Pythagorean.Bohr

open Filter Labels Set
open scoped Topology

variable {G I : Type} [CommGroup G] {f : D → G} {U : Ultrafilter I}

def Observes {X : Type} [CommGroup X] [TopologicalSpace X] (χ : G →* X) :=
  ∀ {J : Type} {W : Ultrafilter J} {b : G} {x : J → G}, Matches W x b →
    Tendsto (fun i => χ (x i)) W (𝓝 (χ b))

def MovingWindow (f : D → G) (B : Finset G) :=
  ∀ {J : Type} (W : Ultrafilter J) (x y q : J → D),
    AtOne W (fun i => x i / (q i * y i)) →
    ∀ {X : Type} [CommGroup X] [TopologicalSpace X] [T2Space X] [IsTopologicalGroup X]
      (χ : G →* X), Observes χ → ∀ a b z,
      Tendsto (fun i => χ (f (x i))) W (𝓝 a) →
      Tendsto (fun i => χ (f (y i))) W (𝓝 b) →
      Tendsto (fun i => χ (f (q i))) W (𝓝 z) →
      ∃ c ∈ B, a = z * b * χ c

theorem moving_window (hf : FiniteDefect f) : ∃ B, MovingWindow f B := by
  classical
  obtain ⟨C,hC⟩ := ratio_window hf
  obtain ⟨L,hL⟩ := hf
  let B := Set.image2 (fun a d => f 1*a*d) (C : Set G) (L : Set G)
  have hb : B.Finite := C.finite_toSet.image2 _ L.finite_toSet
  refine ⟨hb.toFinset,?_⟩
  intro J W x y q h X _ _ _ _ χ hχ a b z hx hy hq
  obtain ⟨c,hc,ht⟩ := hC W 1 x (fun i => q i * y i)
    (by simp only [one_mul]; exact h)
  have hh : ∀ᶠ i in (W : Filter J), ∃ d ∈ (L : Set G),
      f (q i*y i) = f (q i) * f (y i) * d := Eventually.of_forall fun _ => hL _ _
  obtain ⟨d,hd,he⟩ := (W.eventually_exists_mem_iff L.finite_toSet).mp hh
  refine ⟨_,hb.mem_toFinset.mpr ⟨c,hc,d,hd,rfl⟩,?_⟩
  have hl := ((hq.mul hy).mul (hχ ht)).mul_const (χ d)
  simp only [map_mul] at hl ⊢
  rw [← mul_assoc (z*b)]
  apply tendsto_nhds_unique hx
  refine hl.congr' ?_
  filter_upwards [he] with i hi
  rw [hi,map_div,map_mul,map_mul]
  generalize χ (f (q i)) * χ (f (y i)) = r
  rw [mul_comm r,mul_assoc,div_mul_cancel]

theorem circle_limit {X : Type} [TopologicalSpace X] [CompactSpace X]
    (U : Ultrafilter I) (r : I → X) :
    ∃ b, Tendsto r U (𝓝 b) := by
  obtain ⟨b,_,hb⟩ := isCompact_univ.ultrafilter_le_nhds (U.map r) (by simp)
  exact ⟨b,hb⟩

theorem moving_bound {X : Type} [CommGroup X] [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [IsTopologicalGroup X] {k : ℕ} {B : Finset G} (h : MovingWindow f B)
    {x q : I → Fin k → D} {y : I → D} {z : Fin k → X} {a : X}
    (χ : G →* X) (hχ : Observes χ) (hz : Function.Injective z)
    (hr : ∀ l, AtOne U (fun i => x i l / (q i l * y i)))
    (hx : ∀ l, Tendsto (fun i => χ (f (x i l))) U (𝓝 a))
    (hq : ∀ l, Tendsto (fun i => χ (f (q i l))) U (𝓝 (z l))) : k ≤ B.card := by
  obtain ⟨b,hb⟩ := circle_limit U fun i => χ (f (y i))
  choose c hc he using fun l => h U (fun i => x i l) y (fun i => q i l) (hr l)
    χ hχ a b (z l) (hx l) hb (hq l)
  have hi : Function.Injective (fun l => (⟨c l,hc l⟩ : ↥B)) := by
    intro i j hh
    have hh' : c i = c j := congrArg Subtype.val hh
    have hm := (he i).symm.trans (he j)
    rw [hh'] at hm
    exact hz (mul_right_cancel (mul_right_cancel hm))
  simpa using Fintype.card_le_of_injective _ hi

end Pythagorean.Bohr

