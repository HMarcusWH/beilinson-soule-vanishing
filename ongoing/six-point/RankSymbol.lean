import RankSpan
import FramePrimitive
import OneFixed

/-!
Every stable primitive class in degree d at least two is the primitive projection of an ordinary class of rank d−1.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Newton

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}


open WeightProof.OneCycle WeightProof.Frame WeightProof.Cone

def image (F : Type) [Field F] (d n : ℕ) :=
  LinearMap.range (symbol (d := d) (MonoidHom.id (Single F n)))

theorem within {f : G →* Single F m} (h : m ≤ n) (x : Hom G d) :
    symbol f x ∈ image F d n := by
  refine ⟨fwd d ((SquareGL.pad F h).comp f) x,?_⟩
  rw [symbol_comp,MonoidHom.id_comp,symbol_pad]

theorem below [Infinite F] (hn : 0 < n) (x : Level F (n+1) (n+1)) :
    symbol (MonoidHom.id _) x ∈ image F (n+1) n := by
  let W := (image F (n+1) n).comap (symbol (MonoidHom.id (Single F (n+1))))
  apply top_span (W := W) _ _ x
  · rintro _ ⟨y,rfl⟩
    rw [Submodule.mem_comap,symbol_comp,MonoidHom.id_comp]
    have he := within (f := MonoidHom.id (Single F n)) le_rfl y
    rwa [show SquareGL.pad F (Nat.le_succ n) =
      (SquareGL.pad F (Nat.le_succ n)).comp (MonoidHom.id _) from rfl,symbol_pad]
  · rintro _ ⟨y,rfl⟩
    rw [Submodule.mem_comap,symbol_comp,MonoidHom.id_comp]
    let h := diagonal_preserves F n
    have hh := block_fwd h (n+1)
    rw [symbol_apply,hh,← symbol_apply,symbol_join (Nat.succ_pos n)]
    exact (image F (n+1) n).add_mem (within le_rfl _) (within hn _)

theorem project_surj [Infinite F] (hd : 2 ≤ d) :
    Function.Surjective (symbol (d := d) (MonoidHom.id (Single F (d-1)))) := by
  cases d with
  | zero => omega
  | succ n =>
    intro x
    have hp := Nat.succ_pos n
    obtain ⟨y,hy⟩ := stable_surj hp le_rfl (includePrim F (n+1) x)
    have hh := below (by omega : 0 < n) y
    rw [symbol_apply,fwd_id,hy,project_primitive hp] at hh
    exact hh

theorem seen_lower [Infinite F] (hd : 2 ≤ d) (hs : Seen F d w n) :
    Seen F d w (d-1) := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := project_surj hd (symbol (MonoidHom.id _) x)
  exact ⟨y,by rwa [detect_apply,hy,← detect_apply]⟩

theorem first_lt [Infinite F] (hd : 2 ≤ d) (hm : First F d w n) (hs : Seen F d w n) :
    n < d := by
  by_contra hn
  exact hm _ (by omega) (seen_lower hd hs)

#print axioms within
#print axioms below
#print axioms project_surj
#print axioms seen_lower
#print axioms first_lt

end WeightProof.Newton
