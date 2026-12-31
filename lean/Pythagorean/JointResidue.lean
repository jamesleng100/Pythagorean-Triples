import Pythagorean.GridReduction

/-!
# Two distinct primes give independent tests in the complete residue square
-/

noncomputable section

namespace Pythagorean.Concentration

variable {I J : Type} [Fintype I] [Fintype J] {p q N : ℕ}

theorem avg_equiv (e : I ≃ J) (f : J → ℝ) :
    avg (fun i => f (e i)) = avg f := by
  rw [avg,avg,Equiv.sum_comp e f,Fintype.card_congr e]

theorem avg_independent (f : I → ℝ) (g : J → ℝ) :
    avg (fun x : I × J => f x.1 * g x.2) = avg f * avg g := by
  rw [avg_prod]
  simp only [avg_mul]
  unfold avg
  simp only [← Finset.sum_mul]
  ring

def crt (h : p.Coprime q) : Pair (p*q) ≃ Pair p × Pair q :=
  let e := (ZMod.chineseRemainder h).toEquiv
  (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)

theorem crt_apply (h : p.Coprime q) (g : Grid) (x : Grid.Square N) :
    crt h (reduction g (p*q) x) = (reduction g p x,reduction g q x) := by
  change (((ZMod.chineseRemainder h (g.m x)).1,(ZMod.chineseRemainder h (g.n x)).1),
    ((ZMod.chineseRemainder h (g.m x)).2,(ZMod.chineseRemainder h (g.n x)).2)) = _
  rw [map_natCast,map_natCast]
  rfl

theorem joint_estimate [NeZero p] [NeZero q] (g : Grid) (h : p.Coprime q)
    (hc : (p*q).Coprime g.Q) (hd : p*q ≤ N+1) (a : Pair p → Prop) (b : Pair q → Prop) :
    |avg (fun x : Grid.Square N => flag (a (reduction g p x)) * flag (b (reduction g q x))) -
      avg (fun t => flag (a t)) * avg (fun t => flag (b t))| ≤ 3 * (↑(p*q) : ℝ) / (N+1) := by
  let f := fun z : Pair p × Pair q => flag (a z.1) * flag (b z.2)
  have hh := residue_estimate g hc hd (fun z => a (crt h z).1 ∧ b (crt h z).2)
  simp only [← flag_mul] at hh
  change |avg (fun x : Grid.Square N => f (crt h (reduction g (p*q) x))) -
    avg (fun z => f (crt h z))| ≤ _ at hh
  rw [avg_equiv] at hh
  simp only [crt_apply,f] at hh
  rw [← avg_independent]
  exact hh

end Pythagorean.Concentration
