import Pythagorean.LocalDecouple
import Pythagorean.LocalRare
import Pythagorean.LocalPair
import Pythagorean.LocalDefect

/-!
# A summable bound for the complete-residue error at one large prime
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Pythagorean.Cube Sieve Concentration Finset
open scoped Classical

variable {p H : ℕ} {L : Eight → Lattice} {G : Type} [CommGroup G]

def cap (L : Eight → Lattice) :=
  univ.sup fun x : Eight × Eight => (det (L x.1) (L x.2)).natAbs

theorem det_cap (L : Eight → Lattice) (i j : Eight) :
    (det (L i) (L j)).natAbs ≤ cap L :=
  le_sup (f := fun x : Eight × Eight => (det (L x.1) (L x.2)).natAbs) (mem_univ (i,j))

def loss (p : ℕ) := (Fintype.card Eight:ℝ) * (Fintype.card Eight * (8 / (p:ℝ)^2))

theorem prime_discrepancy [NeZero (p^H)] (hL : Separate L)
    (hp : p.Prime) (hl : cap L < p) (hh : 0 < H)
    {W : ZMod (p^H) → G} (hw : ∀ a, ¬ p ∣ a.val → W a = 1) :
    Independent L W (loss p) := by
  intro ψ
  let w := fun i => scalar W (ψ i)
  let f := fun i x => w i (project (p^H) (L i) x)
  let μ := fun i => cmean (w i)
  have hu (i j : Eight) (h : i ≠ j) : IsUnit (det (L i) (L j) : ZMod (p^H)) :=
    unit_det hp (hL i j h) ((det_cap L i j).trans_lt hl) _
  have hm (i : Eight) : cmean (f i) = μ i := by
    have hi : i ≠ (i.1,!i.2) := by
      intro he
      have ha := congrArg Prod.snd he
      cases hi : i.2 <;> simp [hi] at ha
    exact single_mean (hu i _ hi) (w i)
  have hf (i x) : ‖f i x‖ ≤ 1 := norm_scalar _ _ _
  have hr (i : Eight) : avg (fun a => ‖w i a - 1‖) ≤ 2/(p:ℝ) := by
    refine rare_mean hp.pos (dvd_pow_self _ hh.ne') (norm_scalar _ _) ?_
    intro a ha
    simp [w,scalar,hw _ ha]
  have hb (i j) (h : i ≠ j) :
      avg (fun x => ‖f i x - μ i‖ * ‖f j x - 1‖) ≤ 8/(p:ℝ)^2 := by
    refine (pair_mean (hu i j h) (fun a => ‖w i a - μ i‖) (fun a => ‖w j a - 1‖)).trans_le ?_
    have hc := (centered_bound (w i)).trans
      (mul_le_mul_of_nonneg_left (hr i) (by norm_num : (0:ℝ) ≤ 2))
    refine (mul_le_mul hc (hr j) (avg_nonneg (fun _ => norm_nonneg _))
      (by positivity)).trans_eq ?_
    ring
  have hh' := decouple (by positivity : 0 ≤ 8/(p:ℝ)^2) hf hm hb univ
  rw [card_univ] at hh'
  exact hh'

end Pythagorean.Residues

