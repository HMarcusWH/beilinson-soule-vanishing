import FrameFaces
import FrameVertical

/-!
Auxiliary marks with a right action. A row is a family of bar forms.
Only the indicated homogeneous part of a row will be used.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


structure Design (G V : Type) [Group G] where
  act : G → V → V
  unit : ∀ a, act 1 a = a
  mult : ∀ g h a, act (g*h) a = act h (act g a)
  good : List V → Prop
  empty : good []
  transport : ∀ (L : List V), good L → ∀ g, good (L.map (act g))
  sub : ∀ {L K : List V}, K.Sublist L → good L → good K
  turn : ∀ {L : List V}, good L → good (flip L)

variable (B : Design G V)

def room (d : ℕ) := ∀ S : Finset (List V), ∃ a : V,
  ∀ L ∈ S, B.good L → L.length ≤ d → B.good (a::L)

def move (a : G) (L : List V) := L.map (B.act a)

theorem move_one (L : List V) : move B 1 L = L := by
  simp [move,show B.act 1 = id from funext B.unit]

theorem move_mul (a b : G) (L : List V) :
    move B (a*b) L = move B b (move B a L) := by
  rw [move,move,move,List.map_map]
  exact congrArg (fun f => L.map f) (funext (B.mult a b))

theorem move_length (a : G) (L : List V) : (move B a L).length = L.length := List.length_map _

theorem move_flip (a : G) (L : List V) :
    flip (move B a L) = move B a (flip L) := flip_list _ _

def fixers (L : List V) : Subgroup G where
  carrier := {g | move B g L = L}
  one_mem' := move_one B L
  mul_mem' {a b} ha hb := by
    change move B a L = L at ha
    change move B (a*b) L = L
    rw [move_mul,ha]
    exact hb
  inv_mem' {a} ha := by
    change move B a L = L at ha
    change move B a⁻¹ L = L
    exact (by rw [← ha,← move_mul,mul_inv_cancel,move_one,ha])

def Full (p : ℕ) (L : List V) := B.good L ∧ L.length = p

theorem move_full {L : List V} (h : Full B p L) (a : G) : Full B p (move B a L) :=
  ⟨B.transport L h.1 a,(move_length _ _ _).trans h.2⟩

theorem flip_full {L : List V} (h : Full B p L) : Full B p (flip L) :=
  ⟨B.turn h.1,(flip_length _).trans h.2⟩

def Base (p : ℕ) (L : List V) := Full B p L ∧
  ∀ K, Full B p K → ∃ a : G, move B a L = K

def Swap (q : ℕ) (L : List V) := ∃ (t : G) (σ : fixers B L →* fixers B L),
    move B t L = flip L ∧ Shear.Acts t σ ∧ fwd q σ = LinearMap.id

def Exchanges (d : ℕ) := ∀ p q, 2 ≤ p → p+q=d+1 → ∃ L, Base B p L ∧ Swap B q L

abbrev Row (G V : Type) := List V → Form G

def Natural (h : Row G V) := ∀ a L x, h (move B a L) (shift a x) = h L x

def Skew (p : ℕ) (h : Row G V) :=
  ∀ L, Full B p L → 2 ≤ p → h (flip L) = -h L

def Flat (p : ℕ) (h : Row G V) :=
  ∀ L, Full B (p+1) L → faces h L = 0

def Integrates (p q : ℕ) (h g : Row G V) :=
  ∀ L, Full B p L → ∀ x ∈ Degree G q, g L (raw x) = h L x

def Erases (p q : ℕ) (h : Row G V) :=
  ∃ g, Natural B g ∧ Flat B p g ∧ Integrates B p q h g

#print axioms move_one
#print axioms move_mul
#print axioms move_length
#print axioms move_flip
#print axioms move_full
#print axioms flip_full

end WeightProof.Frame
