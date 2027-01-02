import PaintScalar

/-!
With a single repeated choice the nested evaluation has exactly one surviving term per bar simplex. Vertices are listed in reverse order.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V} {h g : Row G V} {L : List V} {f : Form G}

variable {S : Finset G} {A : List V} {a b : V} {z : Chain G}


def trail (B : Design G V) (a : V) : Slat G → List V → List V
  | tip u,L => B.act u a :: L
  | add u s,L => trail B a s (B.act u a :: L)

theorem trail_append (B : Design G V) (a : V) (s : Slat G) (L : List V) :
    trail B a s L = trail B a s [] ++ L := by
  induction s generalizing L with
  | tip => rfl
  | add u s ih =>
    rw [trail,trail,ih (_::_),ih [_],List.append_assoc]
    rfl

theorem trail_length (B : Design G V) (a : V) (s : Slat G) (L : List V) :
    (trail B a s L).length = s.len + 1 + L.length := by
  induction s generalizing L with
  | tip => simp [trail,len,Nat.add_comm]
  | add u s ih => rw [trail,ih,List.length_cons,len];omega

def scan (B : Design G V) (a : V) : ℕ → Row G V → Row G V
  | 0,h => paint B a h
  | d+1,h => paint B a (up (scan B a d h))

theorem scan_right (B : Design G V) (a : V) (d : ℕ) (h : Row G V) :
    scan B a (d+1) h = scan B a d (up (paint B a h)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [scan,ih,scan.eq_2 B a (up (paint B a h))]

theorem scan_eq (B : Design G V) (a : V) (d : ℕ) (h : Row G V) :
    reading B a (List.replicate d a) h = scan B a d h [] := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih => rw [List.replicate_succ,reading,ih,scan_right]

theorem scan_step (B : Design G V) (a : V) (h : Row G V) (d : ℕ)
    (u : G) (s : Slat G) (L : List V) :
    scan B a (d+1) h L (one (add u s)) =
      scan B a d h (B.act u a :: L) (raw (one (add u s))) := by
  rw [scan,paint_one,up_apply]
  rfl

theorem scan_single {t : List V → ℚ} (ht : Signed t) (B : Design G V) (a : V)
    (d : ℕ) (s : Slat G) (hs : s.len = d) (L : List V) :
    scan B a d (scalarRow G t) L (one s) = t (trail B a s L) := by
  induction d generalizing s L with
  | zero =>
    cases s with
    | tip u =>
      rw [scan,paint_one,scalarRow,LinearMap.smul_apply,ε_one]
      change _ • (1 : ℚ) = _
      rw [smul_eq_mul,mul_one]
      rfl
    | add => simp [len] at hs
  | succ d ih =>
    cases s with
    | tip => simp [len] at hs
    | add u s =>
      have he : s.len = d := Nat.succ.inj hs
      let v := B.act u a
      let f := scan B a d (scalarRow G t) (v::L)
      have hd : one s ∈ Degree G d := Finsupp.single_mem_supported _ _ he
      have hh : f (cone u (raw (one s))) + ε (one s) • f (one (tip u)) = 0 := by
        cases d with
        | zero =>
          rw [raw_zero hd,map_zero,map_zero,zero_add]
          unfold f
          rw [ih _ rfl,trail]
          have ht' : t (v::v::L) = -t (v::v::L) := ht [] v v L
          rw [show t (B.act u a :: v :: L) = 0 from (by change t (v::v::L) = 0;linarith),
            smul_zero]
        | succ d =>
          rw [eps_zero (by omega) hd,zero_smul,add_zero]
          have hr : raw (one s) ∈ Degree G d := raw_degree hd
          rw [expand (raw (one s)),map_sum,map_sum]
          refine Finset.sum_eq_zero fun y hy => ?_
          have hl : y.len = d := (Finsupp.mem_supported _ _).mp hr hy
          unfold f
          rw [map_smul,map_smul,cone_one,ih _ (by rw [len,hl]),trail,trail_append]
          have ht' := ht (trail B a y []) v v L
          rw [show t (trail B a y [] ++ B.act u a :: v :: L) = 0 from
            (by change t (trail B a y [] ++ v :: v :: L) = 0;linarith),smul_zero]
      rw [scan_step,trail]
      change f (raw (one (add u s))) = t (trail B a s (v::L))
      have hf : f (one s) = t (trail B a s (v::L)) := ih s he _
      rw [← cone_one,raw_cone,map_sub,map_sub,map_smul,sub_sub,hh,sub_zero,hf]

theorem evaluate_single {t : List V → ℚ} (ht : Signed t) (B : Design G V) (a : V)
    (hz : z ∈ Degree G d) :
    evaluate B a (List.replicate d a) t z = ∑ s ∈ z.support, z s * t (trail B a s []) := by
  rw [evaluate,scan_eq]
  conv_lhs => rw [expand z,map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_smul,scan_single ht _ _ _ _ ((Finsupp.mem_supported _ _).mp hz hs),smul_eq_mul]

#print axioms trail_append
#print axioms trail_length
#print axioms scan_right
#print axioms scan_eq
#print axioms scan_step
#print axioms scan_single
#print axioms evaluate_single

end WeightProof.Frame
