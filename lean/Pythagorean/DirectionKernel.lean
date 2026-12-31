import Pythagorean.DirectionMultiples
import Pythagorean.DifferentialKernel

/-!
# Propagating vanishing of a derivation along the lattice
-/

noncomputable section

namespace Pythagorean.Faces.AxisSystem

variable {E : Type} [Field E] [IsAlgClosed E] {k : Subfield E} [IsAlgClosed k]
    {p C : ℕ} [Fact p.Prime] [CharP E p] {d : AxisSystem k p C}
    {a b : Axis} {S : Subfield E} {f g : E → E}

structure Vanishes (d : AxisSystem k p C) (S : Subfield E) (a : Axis) (f : E → E) : Prop where
  inside : d.P a ≤ S
  kills : Kills (d.P a) f

namespace Vanishes

theorem sub (h : d.Vanishes S a f) (h' : d.Vanishes S a g) :
    d.Vanishes S a (f-g) :=
  ⟨h.inside,fun _ hx => by rw [Pi.sub_apply,h.kills _ hx,h'.kills _ hx,sub_zero]⟩

theorem add (h : d.Vanishes S a f) (h' : d.Vanishes S a g) :
    d.Vanishes S a (f+g) :=
  ⟨h.inside,fun _ hx => by rw [Pi.add_apply,h.kills _ hx,h'.kills _ hx,add_zero]⟩

theorem scale (h : d.Vanishes S a f) (z : E) : d.Vanishes S a (z • f) :=
  ⟨h.inside,fun _ hx => by rw [Pi.smul_apply,h.kills _ hx,smul_zero]⟩

theorem of_scale {z : E} (h : d.Vanishes S a (z • f)) (hz : z ≠ 0) : d.Vanishes S a f :=
  ⟨h.inside,fun _ hx => (mul_eq_zero.mp (h.kills _ hx)).resolve_left hz⟩

theorem opposite (h : d.Vanishes S a f) : d.Vanishes S (-a) f := by
  constructor <;> rw [d.P_neg]
  · exact h.inside
  exact h.kills

theorem join (ha : d.Vanishes S a f) (hb : d.Vanishes S b f)
    (hi : Lin2 a b) (hs : sep S = S) (hf : DifferentialOn S f) :
    d.Vanishes S (a+b) f := by
  have he := sc_le hs ha.inside hb.inside
  exact ⟨(d.P_add hi).trans he,(hf.kill_sc p he ha.kills hb.kills).mono (d.P_add hi)⟩

theorem minus (ha : d.Vanishes S a f) (hb : d.Vanishes S b f)
    (hi : Lin2 a b) (hs : sep S = S) (hf : DifferentialOn S f) :
    d.Vanishes S (a-b) f := by
  rw [sub_eq_add_neg]
  exact ha.join hb.opposite hi.neg_right hs hf

theorem multiple (ha : d.Vanishes S a f) (hu : a ≠ 0) {n : ℕ} (hn : 0 < n) :
    d.Vanishes S (n • a) f :=
  ⟨(d.P_multiple hu hn).trans ha.inside,ha.kills.mono (d.P_multiple hu hn)⟩

theorem translate (ha : d.Vanishes S a f) (hb : d.Vanishes S b f)
    (hi : Lin2 a b) (hs : sep S = S) (hf : DifferentialOn S f) (n : ℕ) :
    d.Vanishes S (n • a+b) f := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    rw [succ_nsmul',add_assoc]
    exact ha.join ih (hi.step n) hs hf

end Vanishes

end Pythagorean.Faces.AxisSystem

