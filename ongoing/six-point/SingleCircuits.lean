import OneSource

/-!
A test at the first weight and the least detecting rank. The input is
an integral circuit of the ordinary bar differential on determinant-one
matrices. There are no diagonal or exterior witnesses in this test.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.SingleCircuits

open WeightProof.Polar WeightProof.Cone WeightProof.OneCycle

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {w : ℕ}

def output (w : ℕ) (x : Cycle (SGroup F n) d) : Bar F d (targetRank F d n) :=
  target F d n w (pushCycle d (SGroup F n).subtype x)

theorem output_iff (hd : 0 < d) (w : ℕ) (x : Cycle (SGroup F n) d) :
    Dies (output w x) ↔ detect w (SGroup F n).subtype (cl d x) = 0 := by
  rw [output,target_iff hd,← fwd_cl,detect_comp,MonoidHom.id_comp]

structure Residual (w m : ℕ) (x : Cycle (SGroup F n) d) : Prop where
  lower : Earlier F w
  rank : w ≤ n
  first : First F d w n
  input : IntegralCircuit d m x.val
  independent : Independent (inclusion x.val)
  resists : Resists d (inclusion x.val)

theorem surviving [IsAlgClosed F] (hw : 2 ≤ w) (hdeg : 2*w ≤ d)
    (he : Earlier F w) (hn : ¬ Vanishes F w d) :
    ∃ (n m : ℕ) (x : Cycle (SGroup F n) d), Residual w m x ∧ ¬ Dies (output w x) := by
  have hd : 0 < d := by omega
  have hs := noSplit he hdeg
  obtain ⟨n,hw',hm,y,hy⟩ := first_seen hd hw hs hn
  obtain ⟨m,z,hz,hc⟩ := circuit_class hd
    (W := LinearMap.ker (detect w (SGroup F n).subtype)) (x := y) hy
  have hn' : detect w (SGroup F n).subtype (cl d z) ≠ 0 := hz
  obtain ⟨_,hi,hr⟩ := source_rigid hd hs hm hn'
  exact ⟨n,m,z,⟨he,hw',hm,hc,hi,hr⟩,fun h => hn' ((output_iff hd _ _).mp h)⟩

def Remaining : Prop :=
  ∀ (k : Type) [Field k], Bounded.Generated k →
    ∀ w d n m, 2 ≤ w → 2*w ≤ d →
      ∀ x : Cycle (SGroup (AlgebraicClosure k) n) d, Residual w m x → Dies (output w x)

theorem field (h : Remaining) (k : Type) [Field k] (hk : Bounded.Generated k)
    (w : ℕ) : ∀ d, 0 < w → 2*w ≤ d → Vanishes (AlgebraicClosure k) w d := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro d hw hd
    by_cases hw' : 2 ≤ w
    · by_contra hn
      obtain ⟨n,m,x,hx,he⟩ := surviving hw' hd (fun i p hi hil hp => ih i hil p hi hp) hn
      exact he (h k hk w d n m hw' hd x hx)
    have h1 : w = 1 := by omega
    subst w
    exact weight_one_field _ _ hd

theorem all_iff : BeilinsonSoule ↔ Remaining := by
  constructor
  · intro h k _ _ w d n _ hw hd x _
    exact (OneCycle.vanishes_iff (by omega) w).mp (h _ _ _ (by omega) hd) n _
  intro h F inst w d hw hd
  exact (Specialization.closure_iff _ _).mpr (fun k _ hk => field h k hk w d hw hd) F

#print axioms output_iff
#print axioms surviving
#print axioms field
#print axioms all_iff

end WeightProof.SingleCircuits
