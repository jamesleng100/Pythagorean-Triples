import Pythagorean.Basic
import Mathlib

/-!
# Compactness and the rational shift

An avoiding integer colouring extends in the sense of finite patterns to
a rational colouring avoiding all rational dilates of the Euclidean triples.
The shift space constructed below is compact, even when it is empty.
-/

namespace Pythagorean

open Set

/-- A common multiple of all denominators in a finite family. -/
theorem clear_denominators {ι : Type*} (s : Finset ι) (q : ι → ℚ)
    (hq : ∀ i, 0 < q i) :
    ∃ d : ℕ, 0 < d ∧ ∀ i ∈ s, ∃ k : ℕ, 0 < k ∧ (d : ℚ) * q i = k := by
  classical
  let d := ∏ i ∈ s, (q i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (q i).den_pos
  refine ⟨d, hd, fun i hi => ?_⟩
  have hdv : (q i).den ∣ d := Finset.dvd_prod_of_mem (fun j => (q j).den) hi
  obtain ⟨u, hu⟩ := hdv
  have he : (d : ℚ) * q i = ((u : ℤ) * (q i).num : ℤ) := by
    have heq := (div_eq_iff (by exact_mod_cast (q i).den_ne_zero :
        ((q i).den : ℚ) ≠ 0)).mp (q i).num_div_den
    rw [hu, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, heq]
    ring
  have hp : (0 : ℚ) < ↑((u : ℤ) * (q i).num) := he ▸ mul_pos (by exact_mod_cast hd) (hq i)
  have hz : (0 : ℤ) < (u : ℤ) * (q i).num := by exact_mod_cast hp
  refine ⟨((u : ℤ) * (q i).num).toNat, by omega, ?_⟩
  rw [he]
  exact_mod_cast (Int.toNat_of_nonneg hz.le).symm

/-- A finite palette gives clopen constraints on the product space. -/
theorem closed_avoid {α : Type*} {r : ℕ} (x y z : α) :
    IsClosed {c : α → Fin r | ¬ Same c x y z} := by
  let f : (α → Fin r) → Fin r × Fin r × Fin r := fun c => (c x, c y, c z)
  have hc : Continuous f :=
    (continuous_apply x).prodMk ((continuous_apply y).prodMk (continuous_apply z))
  let S := {a : Fin r × Fin r × Fin r | ¬ (a.1 = a.2.1 ∧ a.2.1 = a.2.2)}
  exact (isClosed_discrete S).preimage hc

/-- The position q and the shape p of a forbidden pattern. -/
abbrev Index := {q : ℚ // 0 < q} × Param

def avoidAt {r : ℕ} (i : Index) : Set (ℚ → Fin r) :=
  {x | ¬ Same x (i.1.val * i.2.first) (i.1.val * i.2.second) (i.1.val * i.2.third)}

def avoiding (r : ℕ) : Set (ℚ → Fin r) :=
  ⋂ i : Index, avoidAt i

theorem closed_avoiding (r : ℕ) : IsClosed (avoiding r) :=
  isClosed_iInter fun _ => closed_avoid _ _ _

instance (r : ℕ) : CompactSpace (avoiding r) :=
  isCompact_iff_compactSpace.mp (closed_avoiding r).isCompact

/-- Only positive rational coordinates enter the constraints. -/
theorem avoiding_nonempty {r : ℕ} {C : ℕ → Fin r} (hC : ¬ HasTriple C) :
    (avoiding r).Nonempty := by
  classical
  refine CompactSpace.iInter_nonempty (t := fun i => avoidAt (r := r) i) (fun _ => closed_avoid _ _ _) ?_
  intro s
  obtain ⟨d, _, hd⟩ := clear_denominators s (fun i => i.1.val) (fun i => i.1.property)
  refine ⟨fun t => C ⌊(d : ℚ) * t⌋₊, mem_iInter₂.mpr ?_⟩
  intro i hi
  obtain ⟨k, hk, eq⟩ := hd i hi
  intro h
  apply hC
  apply hasTriple_of_param i.2 k hk
  simpa only [Same, ← mul_assoc, eq, ← Nat.cast_mul, Nat.floor_natCast] using h

namespace Shift

variable {r : ℕ}

/-- Multiplication on indices acts by continuous shifts on colourings. -/
def shift (a : {q : ℚ // 0 < q}) (x : avoiding r) : avoiding r := by
  refine ⟨fun t => x.val (a.val * t), mem_iInter.mpr ?_⟩
  intro i
  have hx := mem_iInter.mp x.property (⟨a.val * i.1.val, mul_pos a.property i.1.property⟩, i.2)
  simp only [avoidAt, Set.mem_ofPred_eq, Same, mul_assoc] at hx ⊢
  exact hx

@[simp] theorem shift_apply (a : {q : ℚ // 0 < q}) (x : avoiding r) (t : ℚ) :
    (shift a x).val t = x.val (a.val * t) := rfl

theorem continuous_shift (a : {q : ℚ // 0 < q}) : Continuous (shift (r := r) a) :=
  by
    unfold shift
    apply Continuous.subtype_mk
    exact continuous_pi fun t => (continuous_apply (a.val * t)).comp
      (continuous_subtype_val : Continuous (fun x : avoiding r => x.val))

theorem shift_commute (a b : {q : ℚ // 0 < q}) :
    Function.Commute (shift (r := r) a) (shift b) := by
  intro x
  apply Subtype.ext
  funext t
  simp only [shift_apply, ← mul_assoc, mul_comm a.val b.val]

/-- Evaluation at the identity gives the colour observable. -/
def colour (x : avoiding r) := x.val 1

theorem continuous_colour : Continuous (colour (r := r)) :=
  (continuous_apply 1).comp continuous_subtype_val

theorem no_return (x : avoiding r) (p : Param) :
    ¬ Same (fun a : {q : ℚ // 0 < q} => colour (shift a x))
       ⟨p.first, by exact_mod_cast p.first_pos⟩
       ⟨p.second, by exact_mod_cast p.second_pos⟩
       ⟨p.third, by exact_mod_cast p.third_pos⟩ := by
  have h := mem_iInter.mp x.property (⟨1, by norm_num⟩, p)
  simpa only [avoidAt, Set.mem_ofPred_eq, Same, colour, shift_apply, one_mul, mul_one] using h

end Shift

/-- A finite family of genuine triples sufficient for every colouring of this size. -/
def FiniteObstruction (r : ℕ) : Prop :=
  ∃ s : Finset {t : ℕ × ℕ × ℕ // Triple t.1 t.2.1 t.2.2},
    ∀ c : ℕ → Fin r, ∃ t ∈ s, Same c t.val.1 t.val.2.1 t.val.2.2

theorem finite_obstruction_iff (r : ℕ) :
    FiniteObstruction r ↔ ∀ c : ℕ → Fin r, HasTriple c := by
  classical
  constructor
  · rintro ⟨s, hs⟩ c
    obtain ⟨t, _, h⟩ := hs c
    exact ⟨_, _, _, t.property, h⟩
  · intro h
    by_contra hno
    let I := {t : ℕ × ℕ × ℕ // Triple t.1 t.2.1 t.2.2}
    let K : I → Set (ℕ → Fin r) :=
      fun t => {c | ¬ Same c t.val.1 t.val.2.1 t.val.2.2}
    have hi : ∀ s : Finset I, (⋂ t ∈ s, K t).Nonempty := by
      intro s
      by_contra hempty
      apply hno
      refine ⟨s, fun c => ?_⟩
      by_contra! hn
      exact hempty ⟨c, mem_iInter₂.mpr hn⟩
    obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty (t := K)
      (fun _ => closed_avoid _ _ _) hi
    obtain ⟨x,y,z,ht,hs⟩ := h c
    exact (mem_iInter.mp hc ⟨(x,y,z),ht⟩) hs

end Pythagorean
