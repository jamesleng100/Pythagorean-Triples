import Pythagorean.DifferentialSlopes
import Pythagorean.IndependentDifferential

/-!
# Constructing the three derivations from a single prescribed restriction
-/

noncomputable section

namespace Pythagorean.Faces.AxisSystem

variable {E : Type} [Field E] [IsAlgClosed E] {k : Subfield E} [IsAlgClosed k]
    {p C : ℕ} [Fact p.Prime] [CharP E p] (d : AxisSystem k p C)
    {a b c : Axis} {δ : E → E}

def ambient (a b c : Axis) := sc (sc (d.P a) (d.P b)) (d.P c)

theorem ambient_swap (a b c : Axis) : d.ambient a c b = d.ambient a b c := by
  rw [ambient,ambient,sc_assoc,sc_comm (d.P c),← sc_assoc]

theorem extend_axis (h : Lin3 a b c) (hd : DifferentialOn (d.P a) δ) :
    ∃ f : E → E, DifferentialOn (d.ambient a b c) f ∧
      (∀ x ∈ d.P a, f x = δ x) ∧ Kills (d.P b) f ∧ Kills (d.P c) f := by
  obtain ⟨g,hg,ha,hb⟩ := d.extend_pair h.first_two hd
  obtain ⟨f,hf,hg',hc⟩ := d.extend_third h hg
  exact ⟨f,hf,fun _ hx => (hg' _ (sc_left hx)).trans (ha _ hx),
    fun _ hx => (hg' _ (sc_right hx)).trans (hb _ hx),hc⟩

theorem extend_diagonal (h : Lin3 a b c) (hd : DifferentialOn (d.P a) δ) :
    ∃ f : E → E, DifferentialOn (d.ambient a b c) f ∧
      (∀ x ∈ d.P a, f x = δ x) ∧ Kills (d.P (a+b)) f ∧ Kills (d.P c) f := by
  obtain ⟨f,hf,h'⟩ := d.extend_axis h.plus_second hd
  rw [ambient,d.sc_diagonal h.first_two] at hf
  exact ⟨f,hf,h'⟩

theorem make_frame (h : Lin3 a b c) (hd : DifferentialOn (d.P a) δ) :
    ∃ f t r : E → E, d.Frame (d.ambient a b c) a b c f t r ∧
      ∀ x ∈ d.P a, f x = δ x := by
  obtain ⟨f,hf,ha,hb,hc⟩ := d.extend_axis h hd
  obtain ⟨g,hg,ha',hab,hc'⟩ := d.extend_diagonal h hd
  obtain ⟨l,hl,ha'',hac,hb'⟩ := d.extend_diagonal h.swap_last hd
  rw [d.ambient_swap] at hl
  have a₁ : d.P a ≤ d.ambient a b c := sc_left.trans sc_left
  have b₁ : d.P b ≤ d.ambient a b c := sc_right.trans sc_left
  have c₁ : d.P c ≤ d.ambient a b c := sc_right
  refine ⟨f,f-g,f-l,⟨h,sc_closed _ _,hf,hf.sub hg,hf.sub hl,⟨b₁,hb⟩,⟨c₁,hc⟩,
    ⟨a₁,fun _ hx => sub_eq_zero.mpr ((ha _ hx).trans (ha' _ hx).symm)⟩,
    ⟨c₁,fun _ hx => sub_eq_zero.mpr ((hc _ hx).trans (hc' _ hx).symm)⟩,
    ⟨a₁,fun _ hx => sub_eq_zero.mpr ((ha _ hx).trans (ha'' _ hx).symm)⟩,
    ⟨b₁,fun _ hx => sub_eq_zero.mpr ((hb _ hx).trans (hb' _ hx).symm)⟩,?_,?_⟩,ha⟩
  · rw [sub_sub_cancel]
    exact ⟨(d.P_add h.first_two).trans sc_left,hab⟩
  rw [sub_sub_cancel]
  exact ⟨(d.P_add h.first_last).trans (sc_le (sc_closed _ _) a₁ c₁),hac⟩

theorem frame_at (ha : a ≠ 0) (hd : DifferentialOn (d.P a) δ) :
    ∃ (b c : Axis) (f t r : E → E), d.Frame (d.ambient a b c) a b c f t r ∧
      ∀ x ∈ d.P a, f x = δ x := by
  obtain ⟨b,hb⟩ := (generic_pair ha).exists
  obtain ⟨c,hc⟩ := hb.generic_triple.exists
  exact ⟨b,c,d.make_frame hc hd⟩

theorem kill_prime (ha : a ≠ 0) (hd : DifferentialOn (d.P a) δ) :
    Kills (d.P (p • a)) δ := by
  obtain ⟨b,c,f,t,r,h,hf⟩ := d.frame_at ha hd
  have hp := NeZero.pos p
  intro x hx
  exact (hf _ (d.P_multiple ha hp hx)).symm.trans (h.divisible hp dvd_rfl x hx)

theorem restrict_unit (ha : a ≠ 0) {n : ℕ} (hn : 0 < n) (hp : ¬ p ∣ n)
    (hd : DifferentialOn (d.P a) δ) (hz : Kills (d.P (n • a)) δ) : Kills (d.P a) δ := by
  obtain ⟨b,c,f,t,r,h,hf⟩ := d.frame_at ha hd
  have ht : Kills (d.P (n • a)) f :=
    fun _ hx => (hf _ (d.P_multiple ha hn hx)).trans (hz _ hx)
  exact fun _ hx => (hf _ hx).symm.trans (h.unit hn hp ht _ hx)

end Pythagorean.Faces.AxisSystem

