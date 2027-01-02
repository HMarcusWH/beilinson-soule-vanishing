import IncidenceLift

/-!
A fixed incidence system with a split Jacobian on the necessary equations transports one symbolic chain to all precisions.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.AbelianGrowth WeightProof.PatternTransfer
open Filter SixPoint.Elimination
open scoped Classical

open Matrix MvPolynomial

namespace WeightProof.Incidence

variable {S : Type} [CommRing S] {I : Ideal S} {k d m n : ℕ}
variable {ι κ μ : Type} {x a h : ι → S}


open WeightProof.Jets

def relations (p : κ → MvPolynomial ι S) := Ideal.span (Set.range p)

abbrev algebra (p : κ → MvPolynomial ι S) := MvPolynomial ι S ⧸ relations p

def base (p : κ → MvPolynomial ι S) : S →+* algebra p :=
  (Ideal.Quotient.mk (relations p)).comp MvPolynomial.C

variable {p : κ → MvPolynomial ι S}

theorem point (h : Deep (I^k) (values p x)) :
    ∃ f : algebra p →+* levels I k, f.comp (base p) = test I k := by
  let g := (test I k).comp (eval x)
  have he : relations p ≤ RingHom.ker g := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (h i))
  refine ⟨Ideal.Quotient.lift (relations p) g
    (fun _ hw => RingHom.mem_ker.mp (he hw)), RingHom.ext fun s => ?_⟩
  change test I k (eval x (MvPolynomial.C s)) = _
  rw [eval_C]

theorem finite_level {z : Chain (SquareGL S n)}
    (h : Deep (I^k) (values p x))
    (hf : Filled d m (push (SquareGL.map (base p) n) z)) :
    At I z d m k := by
  obtain ⟨f,he⟩ := point h
  have hc := reduce_cost (SquareGL.map f n) hf
  rw [push_comp,he] at hc
  exact hc

variable [Fintype κ] [Fintype μ] [Fintype ι]
variable {B : Matrix μ κ (MvPolynomial ι S)} {U : Matrix ι κ S} {V : Matrix κ μ S}

variable [DecidableEq κ]

theorem fixed_cost {z : Chain (SquareGL S n)}
    (hB : B *ᵥ p = 0)
    (hs : ∀ i, Deep I ((1 - linearization p a * U - V * rows B a : Matrix κ κ S) i))
    (hp : Deep I (values p a))
    (hf : Filled d m (push (SquareGL.map (base p) n) z)) (t : ℕ) :
    At I z d m t := by
  obtain ⟨y,_,hy⟩ := lift_all hB hs hp t
  exact descend_level I z (Nat.le_succ t) (finite_level hy hf)

theorem generic_cost [IsDomain S] [IsNoetherianRing S] (hi : I ≠ ⊤)
    {F : Type} [Field F] [IsAlgClosed F] {f : S →+* F} (h : Function.Injective f)
    {z : Chain (SquareGL S n)}
    (hB : B *ᵥ p = 0)
    (hs : ∀ i, Deep I ((1 - linearization p a * U - V * rows B a : Matrix κ κ S) i))
    (hp : Deep I (values p a))
    (hf : Filled d m (push (SquareGL.map (base p) n) z)) :
    Filled d m (push (SquareGL.map f n) z) :=
  reflect_powers hi h z (Eventually.of_forall (fixed_cost hB hs hp hf)).frequently

#print axioms point
#print axioms finite_level
#print axioms fixed_cost
#print axioms generic_cost

end WeightProof.Incidence
