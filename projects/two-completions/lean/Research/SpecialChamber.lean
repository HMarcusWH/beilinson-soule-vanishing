module

public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! The exceptional chamber in four coordinates, in both directions. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace BeilinsonSoule.SpecialChamber

variable {k : Type} [Field k]

structure Vec (k : Type) where
  x : k
  y : k
  z : k
  h : k

omit [Field k] in
@[ext] theorem ext {u v : Vec k} (a : u.x = v.x) (b : u.y = v.y)
    (c : u.z = v.z) (d : u.h = v.h) : u = v := by
  cases u; cases v; simp_all

def pair (u v : Vec k) := u.x*v.h + u.y*v.z - u.z*v.y - u.h*v.x

def step (u : Vec k) (s : k) (v : Vec k) : Vec k :=
  let f := s*pair u v
  ⟨v.x + f*u.x, v.y + f*u.y, v.z + f*u.z, v.h + f*u.h⟩

def dil (t : k) (v : Vec k) : Vec k := ⟨t*v.x,v.y,v.z,v.h/t⟩
def undil (t : k) (v : Vec k) : Vec k := ⟨v.x/t,v.y,v.z,t*v.h⟩

theorem inverse (t : k) (ht : t ≠ 0) (v : Vec k) :
    undil t (dil t v) = v ∧ dil t (undil t v) = v := by
  constructor <;> ext <;> simp [dil,undil,ht] <;> field_simp

theorem symplectic (t : k) (ht : t ≠ 0) (u v : Vec k) :
    pair (dil t u) (dil t v) = pair u v := by
  dsimp [dil,pair]
  field_simp

def turn : Fin 4 → Vec k → Vec k
  | 0, v => v
  | 1, v => ⟨v.y,v.x,v.h,v.z⟩
  | 2, v => ⟨v.y,-v.h,v.x,v.z⟩
  | 3, v => ⟨-v.h,v.y,v.z,v.x⟩

theorem preserves (i : Fin 4) (v w : Vec k) :
    pair (turn i v) (turn i w) = pair v w := by
  fin_cases i <;> dsimp [turn,pair] <;> ring

def src (t a : k) (u : Vec k) : Vec k :=
  ⟨t*(-1/a+t*u.x), t*u.y, t*u.z, 1+t*u.h⟩

def dst (t a : k) (u : Vec k) : Vec k :=
  ⟨-1/a+t*u.x, t*u.y, t*u.z,t*(1+t*u.h)⟩

theorem first (t a : k) (ht : t ≠ 0) (u : Vec k) :
    undil t (src t a u) = dst t a u := by ext <;> simp [src,dst,undil,ht]

theorem initial (a : k) (u : Vec k) :
    src 0 a u = ⟨0,0,0,1⟩ ∧ dst 0 a u = ⟨-1/a,0,0,0⟩ := by
  constructor <;> ext <;> simp [src,dst]

def g (t a : k) (u v : Vec k) :=
  -v.h/a + t*(u.x*v.h + u.y*v.z - u.z*v.y - (1+t*u.h)*v.x)

theorem local_pair (t a : k) (ht : t ≠ 0) (u v : Vec k) :
    pair (src t a u) (dil t v) = g t a u v ∧
    pair (dst t a u) v = g t a u v := by
  constructor <;> dsimp [pair,src,dst,dil,g] <;> field_simp <;> ring

theorem forward (t a : k) (ht : t ≠ 0) (ha : a ≠ 0) (u v : Vec k) :
    step (src t a u) (a/t) (dil t v) =
      ⟨t*v.x+a*g t a u v*(-1/a+t*u.x), v.y+a*g t a u v*u.y,
        v.z+a*g t a u v*u.z,
        a*(u.x*v.h + u.y*v.z - u.z*v.y - (1+t*u.h)*v.x) +
          a*g t a u v*u.h⟩ := by
  unfold step
  rw [(local_pair t a ht u v).1]
  ext <;> dsimp [src,dil]
  all_goals dsimp [g]
  all_goals field_simp
  all_goals ring

def tail (t a : k) (u v : Vec k) :=
  (-1/a+t*u.x)*v.h + u.y*v.z-u.z*v.y-u.h*v.x

def back (t a : k) (u v : Vec k) := -v.x + t * tail t a u v

theorem inv_pair (t a : k) (ht : t ≠ 0) (u v : Vec k) :
    pair (dst t a u) (undil t v) = back t a u v := by
  dsimp [dst,undil,pair,back,tail]
  field_simp
  ring

theorem backward (t a : k) (ht : t ≠ 0) (ha : a ≠ 0) (u v : Vec k) :
    step (dst t a u) (-a/t) (undil t v) =
      ⟨tail t a u v - a*back t a u v*u.x,
        v.y-a*back t a u v*u.y, v.z-a*back t a u v*u.z,
        t*v.h-a*back t a u v*(1+t*u.h)⟩ := by
  unfold step
  rw [inv_pair t a ht u v]
  ext <;> dsimp [dst,undil,back] <;> field_simp <;> ring

def jet (t d : k) (v : Vec k) : Vec k :=
  ⟨v.x/t+d*v.h,v.y,v.z,t*v.h⟩

def slope (t d : k) (v w : Vec k) : Vec k :=
  ⟨w.x/t-v.x/t^2+d*w.h,w.y,w.z,v.h+t*w.h⟩

theorem change (t d : k) (ht : t ≠ 0) (v w : Vec k) :
    pair (jet t d v) (slope t d v w) =
      pair v w + 2*v.x*v.h/t + d*v.h^2 := by
  dsimp [pair,jet,slope]
  field_simp
  ring

theorem retune (t d : k) (v : Vec k) (ht : t ≠ 0) :
    undil t (step ⟨1,0,0,0⟩ (t*d) v) = jet t d v := by
  ext <;> dsimp [step,pair,jet,undil] <;> field_simp <;> ring

theorem source_shift (d : k) (w : Vec k) :
    pair (⟨0,0,0,1⟩ : Vec k) ⟨w.x+d,w.y,w.z,w.h⟩ =
      pair (⟨0,0,0,1⟩ : Vec k) w - d := by
  dsimp [pair]
  ring

end BeilinsonSoule.SpecialChamber
