import SlotGroup

/-!
Order-preserving reindexing realizes the even, odd and spare placements.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Socket

variable {R : Type} [Ring R]

open WeightProof.Pass

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]


structure Lane where
  seq : ℕ → ℕ
  mono : StrictMono seq

def loadAt (F V : Type) [Field F] [AddCommGroup V] [Module F V] (f : Lane) : Op F V where
  toFun x j := if h : j ∈ Set.range f.seq then x h.choose else 0
  map_add' x y := by funext j; by_cases h : j ∈ Set.range f.seq <;>
    simp only [h,Pi.add_apply,dite_true,dite_false,add_zero]
  map_smul' c x := by funext j; by_cases h : j ∈ Set.range f.seq <;>
    simp only [h,Pi.smul_apply,RingHom.id_apply,dite_true,dite_false,smul_zero]

def readAt (F V : Type) [Field F] [AddCommGroup V] [Module F V] (f : Lane) : Op F V where
  toFun x n := x (f.seq n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem at_seq (f : Lane) (x : Rail V) (n : ℕ) :
    loadAt F V f x (f.seq n) = x n := by
  have hh : f.seq n ∈ Set.range f.seq := ⟨n,rfl⟩
  change (if h : f.seq n ∈ Set.range f.seq then x h.choose else 0) = _
  rw [dite_eq_left hh,f.mono.injective hh.choose_spec]

theorem off_seq (f : Lane) (x : Rail V) {j : ℕ} (hj : j ∉ Set.range f.seq) :
    loadAt F V f x j = 0 := by
  change (if h : j ∈ Set.range f.seq then x h.choose else 0) = _
  rw [dite_eq_right hj]

def along (F V : Type) [Field F] [AddCommGroup V] [Module F V] (f : Lane) : Slot (Op F V) where
  i := loadAt F V f
  p := readAt F V f
  ret := by ext x n; exact at_seq (F := F) f x n

def Good (a : Slot (Op F V)) := ∀ x, Wide x → Wide (a.i*x) ∧ Wide (x*a.p)

theorem good_times {a b : Slot (Op F V)} (ha : Good a) (hb : Good b) : Good (times a b) := by
  intro x hx
  change Wide (a.i*b.i*x) ∧ Wide (x*(b.p*a.p))
  rw [mul_assoc,← mul_assoc x]
  exact ⟨(ha _ (hb _ hx).1).1,(ha _ (hb _ hx).2).2⟩

theorem good_same : Good (same (Op F V)) := by
  intro x hx
  simpa only [same,one_mul,mul_one,and_self] using hx

theorem along_good (f : Lane) : Good (along F V f) := by
  intro x hx
  obtain ⟨n,hn⟩ := hx
  have hc := holds_trans (cut_le (f.mono.id_le n)) hn
  have hl : cut F V (f.seq n) * loadAt F V f = loadAt F V f * cut F V n := by
    ext y j
    rw [Module.End.mul_apply,Module.End.mul_apply,cut_apply]
    by_cases h : j ∈ Set.range f.seq
    · obtain ⟨i,rfl⟩ := h
      simp only [at_seq,cut_apply,f.mono.lt_iff_lt]
    · rw [off_seq _ _ h,off_seq _ _ h,ite_self]
  have hr : readAt F V f * cut F V (f.seq n) = cut F V n * readAt F V f := by
    ext y j
    change cut F V (f.seq n) y (f.seq j) = cut F V n (readAt F V f y) j
    simp only [cut_apply,f.mono.lt_iff_lt]; rfl
  change Wide (loadAt F V f*x) ∧ Wide (x*readAt F V f)
  refine ⟨⟨f.seq n,?_,?_⟩,⟨f.seq n,?_,?_⟩⟩
  · rw [← mul_assoc,hl,mul_assoc,hn.1]
  · rw [mul_assoc,hc.2]
  · rw [← mul_assoc,hc.1]
  · rw [mul_assoc,hr,← mul_assoc,hn.2]

def evenLane : Lane := ⟨fun i => 2*i,fun i j h => by dsimp; omega⟩
def oddLane : Lane := ⟨fun i => 2*i+1,fun i j h => by dsimp; omega⟩
def spare (n : ℕ) : Lane := ⟨fun i => n+i,fun i j h => by dsimp; omega⟩

theorem lanes_apart : Apart (along F V evenLane) (along F V oddLane) := by
  constructor
  · ext x i
    refine off_seq (F := F) oddLane x (j := 2*i) ?_
    rintro ⟨j,h⟩
    change 2*j+1 = 2*i at h
    omega
  · ext x i
    refine off_seq (F := F) evenLane x (j := 2*i+1) ?_
    rintro ⟨j,h⟩
    change 2*j = 2*i+1 at h
    omega

theorem spare_off (n : ℕ) :
    cut F V n * (along F V (spare n)).i = 0 ∧
    (along F V (spare n)).p * cut F V n = 0 := by
  constructor
  · ext x i
    change cut F V n (loadAt F V (spare n) x) i = 0
    rw [cut_apply]
    split
    · apply off_seq
      rintro ⟨j,h⟩
      change n+j=i at h
      omega
    · rfl
  · ext x i
    change cut F V n x (n+i) = 0
    rw [cut_apply,ite_eq_right (by omega)]

#print axioms at_seq
#print axioms off_seq
#print axioms good_times
#print axioms good_same
#print axioms along_good
#print axioms lanes_apart
#print axioms spare_off

end WeightProof.Socket
