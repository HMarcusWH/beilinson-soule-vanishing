module

public import Research.FrameRoute

/-!
The six words for the two odd permutation types. Each cost vector
comes from one monomial order on the two-parameter cover. The three
adjacent transpositions s,t,u move slots and f changes the frame.
-/

@[expose] public section

set_option autoImplicit false

namespace BeilinsonSoule.CubicPaths

open BeilinsonSoule.FrameRoute BeilinsonSoule.OrderWitness
open BeilinsonSoule.FrameRoute.Op

variable {k V : Type} [Field k] [Zero V]

def ab4 : List Op := [s,t,f,t,f,s,t,f,t,s,t,f,t,s,f,s,u,t]

theorem ab4_valid : valid ab4 (-8,-1,6,2) = true := by decide

theorem ab4_charge : charge ab4 (-1,0,0,-4) = (1,1,0,0) := by decide

theorem ab4_zero (F : Q kˣ → V) (laws : Law F) (v : Order k) (p : Q kˣ)
    (price : cost v p = (-8,-1,6,2)) (relation : mon (-1,0,0,-4) p = 1) :
    F p = 0 := by
  exact pair_end F laws v ab4 p _ (by rw [price]; exact ab4_valid) relation ab4_charge

def ac4 : List Op := [s,f,s,t,f,u,t,f,s,u,t]

theorem ac4_valid : valid ac4 (4,3,-2,2) = true := by decide

theorem ac4_charge : charge ac4 (-1,0,0,2) = (1,1,0,0) := by decide

theorem ac4_zero (F : Q kˣ → V) (laws : Law F) (v : Order k) (p : Q kˣ)
    (price : cost v p = (4,3,-2,2)) (relation : mon (-1,0,0,2) p = 1) :
    F p = 0 := by
  exact pair_end F laws v ac4 p _ (by rw [price]; exact ac4_valid) relation ac4_charge

def bc4 : List Op := [u,t,u,f,t,f,u,t,f,s,u,t]

theorem bc4_valid : valid bc4 (-5,-1,6,-2) = true := by decide

theorem bc4_charge : charge bc4 (0,2,0,-1) = (1,1,0,0) := by decide

theorem bc4_zero (F : Q kˣ → V) (laws : Law F) (v : Order k) (p : Q kˣ)
    (price : cost v p = (-5,-1,6,-2)) (relation : mon (0,2,0,-1) p = 1) :
    F p = 0 := by
  exact pair_end F laws v bc4 p _ (by rw [price]; exact bc4_valid) relation bc4_charge

def ab23 : List Op := [s,f,s,u,t,u,f,t,f,s,u,t]

theorem ab23_valid : valid ab23 (8,-2,0,2) = true := by decide

theorem ab23_charge : charge ab23 (-1,-3,1,1) = (1,1,0,0) := by decide

theorem ab23_zero (F : Q kˣ → V) (laws : Law F) (v : Order k) (p : Q kˣ)
    (price : cost v p = (8,-2,0,2)) (relation : mon (-1,-3,1,1) p = 1) :
    F p = 0 := by
  exact pair_end F laws v ab23 p _ (by rw [price]; exact ab23_valid) relation ab23_charge

def ac23 : List Op := [s,f,t,f,t,s,t,u,f,u,t,s,f,s,u,t,u,f,u,t,s,t,f,t,s,u,f,t,s]

theorem ac23_valid : valid ac23 (7,-1,1,-9) = true := by decide

theorem ac23_charge : charge ac23 (-2,-6,-1,-1) = (1,0,0,0) := by decide

theorem ac23_zero (F : Q kˣ → V) (laws : Law F) (v : Order k) (p : Q kˣ)
    (price : cost v p = (7,-1,1,-9)) (relation : mon (-2,-6,-1,-1) p = -1) :
    F p = 0 := by
  exact one_end F laws v ac23 p _ (by rw [price]; exact ac23_valid) relation ac23_charge

def bc23 : List Op := [f,t,u,f,t,f,u,t,f,t,f,t,s]

theorem bc23_valid : valid bc23 (3,-1,3,1) = true := by decide

theorem bc23_charge : charge bc23 (2,2,-1,-1) = (1,0,0,0) := by decide

theorem bc23_zero (F : Q kˣ → V) (laws : Law F) (v : Order k) (p : Q kˣ)
    (price : cost v p = (3,-1,3,1)) (relation : mon (2,2,-1,-1) p = -1) :
    F p = 0 := by
  exact one_end F laws v bc23 p _ (by rw [price]; exact bc23_valid) relation bc23_charge

end BeilinsonSoule.CubicPaths
