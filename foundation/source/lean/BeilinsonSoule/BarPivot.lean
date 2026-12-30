module

public import BeilinsonSoule.BarSparse
public import Mathlib.Tactic.Ring

/-!
Cost of one more support size. If a large pivot does not already solve the
cycle, its residual gives another input with the same root on a proper
support. A small pivot for that input works on the original cycle.

The finite table coverage and the repeated-vertex homotopy are hypotheses
of the numerical corollary. Certificates for them are checked separately.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Bar.Pivot
open Finset

variable {G : Type*} [Group G] {N k m C : ℕ} {u z : Chain G} {w : List G}

def Input (N : ℕ) (z : Chain G) := Cycle N z ∧ norm z = z

def Budget (N C : ℕ) (z : Chain G) :=
  ∃ h, Solves N z h ∧ h.support.card ≤ C

def Move (N C : ℕ) (z : Chain G) (w : List G) :=
  ∃ y, Input N y ∧ y.support ⊆ z.support ∧ y w = z w ∧ Budget N C y

def Table (G : Type*) [Group G] (N m C : ℕ) :=
  ∀ (z : Chain G), Input N z → z.support.card ≤ m →
    ∀ w ∈ z.support, w.Nodup → Move N C z w

def Repeated (G : Type*) [Group G] (N C : ℕ) :=
  ∀ (z : Chain G), Input N z → (∀ w ∈ z.support, ¬w.Nodup) → Budget N (C*z.support.card) z

theorem Input.sub (a : Input N z) (b : Input N u) : Input N (z-u) := by
  refine ⟨⟨a.1.1.sub b.1.1, ?_⟩, ?_⟩
  · rw [map_sub,map_sub,a.1.2,b.1.2,sub_zero]
  · rw [map_sub,a.2,b.2]

theorem Input.scale (a : Input N z) (r : ℚ) : Input N (r • z) := by
  refine ⟨⟨a.1.1.scale r, ?_⟩, ?_⟩
  · rw [map_smul,map_smul,a.1.2,smul_zero]
  · rw [map_smul,a.2]

theorem Budget.add (a : Budget N C z) (b : Budget N k u) : Budget N (C+k) (z+u) := by
  classical
  obtain ⟨h,hh,hc⟩ := a
  obtain ⟨t,th,tc⟩ := b
  refine ⟨h+t,⟨hh.1.add th.1, ?_⟩, ?_⟩
  · rw [map_add,map_add,hh.2,th.2,map_add]
  · exact (card_le_card Finsupp.support_add).trans
      ((card_union_le _ _).trans (Nat.add_le_add hc tc))

theorem Budget.inc (a : Budget N C z) (le : C ≤ k) : Budget N k z := by
  obtain ⟨h,hh,hc⟩ := a
  exact ⟨h,hh,hc.trans le⟩

omit [Group G] in
theorem residual (s : u.support ⊆ z.support) : (z-u).support ⊆ z.support := by
  classical
  exact Finsupp.support_sub.trans (union_subset (Subset.refl _) s)

omit [Group G] in
theorem smaller (s : u.support ⊆ z.support) (hw : w ∈ z.support) (e : u w = z w) :
    (z-u).support.card < z.support.card := by
  apply card_lt_card
  refine ⟨residual s,fun h => ?_⟩
  have h0 := Finsupp.mem_support_iff.mp (h hw)
  exact h0 (by rw [Finsupp.sub_apply,e,sub_self])

theorem use_move (a : Input N z) (hw : w ∈ z.support) (h : Move N C z w)
    (ih : ∀ t : Chain G, Input N t → t.support.card < z.support.card →
      Budget N (C*t.support.card) t) :
    Budget N (C*z.support.card) z := by
  obtain ⟨y,b,sub,e,fill⟩ := h
  have lt := smaller sub hw e
  have hc := (ih _ (a.sub b) lt).add fill
  rw [sub_add_cancel] at hc
  apply hc.inc
  simpa only [Nat.mul_succ] using Nat.mul_le_mul_left C lt

theorem small {z : Chain G} (tab : Table G N m C) (rep : Repeated G N C)
    (a : Input N z) (le : z.support.card ≤ m) : Budget N (C*z.support.card) z := by
  by_cases root : ∃ w ∈ z.support, w.Nodup
  · obtain ⟨w,hw,nd⟩ := root
    apply use_move a hw (tab z a le w hw nd)
    intro t ht lt
    exact small (z:=t) tab rep ht (lt.le.trans le)
  · exact rep z a (fun v hv nd => root ⟨v,hv,nd⟩)
termination_by z.support.card

/-- A nonzero residual preserves the root and can cancel another word.
This statement uses the actual orbit coefficients of the input. -/
theorem shorter (a : Input N z) (b : Input N u) (sub : u.support ⊆ z.support)
    (hw : w ∈ z.support) (e : u w = z w) (ne : z-u ≠ 0) :
    ∃ t, Input N t ∧ t.support ⊆ z.support ∧ t.support.card < z.support.card ∧
      w ∈ t.support ∧ t w = z w := by
  obtain ⟨v,hv⟩ := Finsupp.support_nonempty_iff.mpr ne
  let r := z v / (z-u) v
  have hs : (r • (z-u)).support ⊆ z.support :=
    Finsupp.support_smul.trans (residual sub)
  have he : (r • (z-u)) v = z v := by
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ _ (Finsupp.mem_support_iff.mp hv)
  have ht : (z-r • (z-u)) w = z w := by
    rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.sub_apply,e,sub_self,smul_zero,sub_zero]
  exact ⟨_, a.sub ((a.sub b).scale r), residual hs, smaller hs (residual sub hv) he,
      Finsupp.mem_support_iff.mpr (ht.symm ▸ Finsupp.mem_support_iff.mp hw),ht⟩

theorem last (tab : Table G N m C) (big : Table G N (m+1) k) (rep : Repeated G N C)
    (cost : k ≤ C*(m+1)) (a : Input N z) (le : z.support.card ≤ m+1) :
    Budget N (C*z.support.card) z := by
  by_cases old : z.support.card ≤ m
  · exact small tab rep a old
  have sz : z.support.card = m+1 := by omega
  by_cases root : ∃ w ∈ z.support, w.Nodup
  · obtain ⟨w,hw,nd⟩ := root
    obtain ⟨u,b,sub,e,fill⟩ := big z a le w hw nd
    by_cases zero : z-u = 0
    · have h : u = z := (sub_eq_zero.mp zero).symm
      rw [h] at fill
      exact fill.inc (by rwa [sz])
    obtain ⟨t,ht,st,lt,hw',et⟩ := shorter a b sub hw e zero
    obtain ⟨y,hy,sy,ey,fy⟩ := tab t ht (by omega) w hw' nd
    apply use_move a hw ⟨y,hy,sy.trans st,ey.trans et,fy⟩
    exact fun _ ha l => small tab rep ha (by omega)
  · exact rep z a (fun v hv nd => root ⟨v,hv,nd⟩)

theorem eight (tab : Table G 5 7 23) (big : Table G 5 8 78) (rep : Repeated G 5 23)
    (a : Input 5 z) (le : z.support.card ≤ 8) : Budget 5 (23*z.support.card) z :=
  last tab big rep (by decide) a le

end BeilinsonSoule.Bar.Pivot
