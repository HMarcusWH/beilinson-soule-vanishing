module

public import BeilinsonSoule.WebJets
public import BeilinsonSoule.CoverFresh

/-!
The Lie algebra calculation for intersections of projective patches.
The entries h,e,f stand for the traceless matrix with diagonal h,-h,
upper right e and lower left f.  All operations are pointwise.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Projective

variable {F I : Type*} [Field F]

/-- A space of families containing the constant diagonal and closed
under the operations used in the proof. -/
structure Families (I F : Type*) [Field F] where
  mem : (I → F) → (I → F) → (I → F) → Prop
  const (a b c : F) : mem (fun _ => a) (fun _ => b) (fun _ => c)
  sub {a b c x y z} : mem a b c → mem x y z → mem (a-x) (b-y) (c-z)
  lie {a b c x y z} : mem a b c → mem x y z →
    mem (b*z-c*y) (2*(a*y-b*x)) (2*(c*x-a*z))

namespace Families

variable (R : Families I F)

def scalar (x : I → F) : Prop := R.mem x 0 0

def same (i j : I) : Prop :=
  ∀ a b c, R.mem a b c → a i = a j ∧ b i = b j ∧ c i = c j

theorem scalarConst (t : F) : R.scalar (fun _ => t) := R.const t 0 0

theorem scalarSub {a b} (ha : R.scalar a) (hb : R.scalar b) : R.scalar (a-b) := by
  unfold scalar
  simpa only [sub_self] using R.sub ha hb

variable [CharZero F]

theorem diagonal {a b c} (h : R.mem a b c) : R.scalar a := by
  have H := R.const (1/2) 0 0
  have h₁ := R.lie H h
  have h₂ := R.sub h (R.lie H h₁)
  unfold scalar
  convert h₂ using 1 <;> ext i <;> simp

theorem entries {a b c} (h : R.mem a b c) :
    R.scalar a ∧ R.scalar b ∧ R.scalar c := by
  refine ⟨R.diagonal h, ?_, ?_⟩
  · have hb := R.diagonal (R.lie h (R.const 0 0 1))
    convert hb using 1
    ext i
    simp
  · have hc := R.diagonal (R.lie (R.const 0 1 0) h)
    convert hc using 1
    ext i
    simp

theorem upper {x} (hx : R.scalar x) : R.mem 0 x 0 := by
  have h := R.lie hx (R.const 0 (1/2) 0)
  convert h using 1 <;> ext i <;> simp
  ring

theorem lower {x} (hx : R.scalar x) : R.mem 0 0 x := by
  have h := R.lie (R.const 0 0 (1/2)) hx
  convert h using 1 <;> ext i <;> simp

theorem scalarMul {a b} (ha : R.scalar a) (hb : R.scalar b) : R.scalar (a*b) := by
  simpa using R.diagonal (R.lie (R.upper ha) (R.lower hb))

theorem assemble {a b c} (ha : R.scalar a) (hb : R.scalar b) (hc : R.scalar c) :
    R.mem a b c := by
  have h := R.sub (R.sub ha (R.sub (R.const 0 0 0) (R.upper hb)))
    (R.sub (R.const 0 0 0) (R.lower hc))
  convert h using 1 <;> ext i <;> simp

theorem separate (i j : I) (hn : ¬R.same i j) :
    ∃ x, R.scalar x ∧ x i = 1 ∧ x j = 0 := by
  obtain ⟨a,ha,ne⟩ : ∃ a : I → F, R.scalar a ∧ a i ≠ a j := by
    by_contra no
    apply hn
    intro a b c h
    obtain ⟨ha,hb,hc⟩ := R.entries h
    exact ⟨Classical.byContradiction fun e => no ⟨a,ha,e⟩, Classical.byContradiction fun e => no ⟨b,hb,e⟩,
      Classical.byContradiction fun e => no ⟨c,hc,e⟩⟩
  refine ⟨_,R.scalarMul (R.scalarSub ha (R.scalarConst (a j)))
    (R.scalarConst ((a i - a j)⁻¹)),?_,?_⟩
  · exact mul_inv_cancel₀ (sub_ne_zero.mpr ne)
  · change (a j - a j) * _ = 0
    rw [sub_self, zero_mul]

theorem isolate (i : I) (s : Finset I) :
    ∃ a, R.scalar a ∧ a i = 1 ∧ ∀ j ∈ s, ¬R.same i j → a j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,R.scalarConst 1,rfl,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨a,ha,hi,zero⟩ := ih
    by_cases eq : R.same i j
    · refine ⟨a,ha,hi,?_⟩
      intro k hk ne
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (ne eq).elim
      exact zero k hk ne
    obtain ⟨b,hb,hb₁,hb₀⟩ := R.separate i j eq
    refine ⟨_,R.scalarMul ha hb,by simp [hi,hb₁],?_⟩
    intro k hk ne
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simp [hb₀]
    simp [zero k hk ne]

/-- Each simultaneous equality block supports its own full copy of sl₂. -/
theorem block [Fintype I] (i : I) (h e f : F) :
    ∃ a b c, R.mem a b c ∧
      (∀ j, R.same i j → a j = h ∧ b j = e ∧ c j = f) ∧
      (∀ j, ¬R.same i j → a j = 0 ∧ b j = 0 ∧ c j = 0) := by
  obtain ⟨x,hx,hi,hzero⟩ := R.isolate i Finset.univ
  refine ⟨_,_,_,R.assemble (R.scalarMul hx (R.scalarConst h))
    (R.scalarMul hx (R.scalarConst e)) (R.scalarMul hx (R.scalarConst f)),?_,?_⟩
  · intro j hj
    have H : x j = 1 := (hj _ _ _ hx).1.symm.trans hi
    simp [H]
  · intro j hj
    simp [hzero j (Finset.mem_univ _) hj]

end Families
end BeilinsonSoule.Projective
