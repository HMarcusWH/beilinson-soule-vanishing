module

public import BeilinsonSoule.SixLabels

/-!
Symmetries of the six labels. The first four chart substitutions
are adjacent projective re-orderings followed by conjugation. The
last substitution exchanges the two intersections of a line and
a circle. Only the induced chart equations are assumed.
-/

@[expose] public section

namespace BeilinsonSoule.Six

variable {G V : Type*} [AddCommGroup G]

def actA (x : Labels G) : Labels G := ⟨x.b,x.a,x.e,x.f,x.c,x.d⟩
def stepA (t : Chart G) : Chart G :=
  ⟨t.A,t.B,t.A-t.C,t.B-t.D,t.A+t.B-t.E⟩

theorem totalA (x : Labels G) : total (actA x) = total x := by
  simp only [total, actA]
  abel

theorem chartA (x : Labels G) (bal : total x = 0) :
    chart (actA x) = stepA (chart x) := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  simp only [total] at bal
  have ez : f = -(a+b+c+d+e) := by
    calc
      _ = a+b+c+d+e+f - (a+b+c+d+e) := by abel
      _ = _ := by rw [bal, zero_sub]
  subst f
  simp only [chart, actA, stepA]
  congr 1 <;> abel

def actB (x : Labels G) : Labels G := ⟨x.c,x.d,x.a,x.b,x.f,x.e⟩
def stepB (t : Chart G) : Chart G :=
  ⟨-t.C,-t.D,-t.A,-t.B,-t.E⟩

theorem totalB (x : Labels G) : total (actB x) = total x := by
  simp only [total, actB]
  abel

theorem chartB (x : Labels G) (bal : total x = 0) :
    chart (actB x) = stepB (chart x) := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  simp only [total] at bal
  have ez : f = -(a+b+c+d+e) := by
    calc
      _ = a+b+c+d+e+f - (a+b+c+d+e) := by abel
      _ = _ := by rw [bal, zero_sub]
  subst f
  simp only [chart, actB, stepB]
  congr 1 <;> abel

def actC (x : Labels G) : Labels G := ⟨x.b,x.a,x.f,x.e,x.d,x.c⟩
def stepC (t : Chart G) : Chart G :=
  ⟨t.A,t.A-t.B,t.A-t.C,t.A-t.E,t.A-t.D⟩

theorem totalC (x : Labels G) : total (actC x) = total x := by
  simp only [total, actC]
  abel

theorem chartC (x : Labels G) (bal : total x = 0) :
    chart (actC x) = stepC (chart x) := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  simp only [total] at bal
  have ez : f = -(a+b+c+d+e) := by
    calc
      _ = a+b+c+d+e+f - (a+b+c+d+e) := by abel
      _ = _ := by rw [bal, zero_sub]
  subst f
  simp only [chart, actC, stepC]
  congr 1 <;> abel

def actD (x : Labels G) : Labels G := ⟨x.c,x.e,x.a,x.f,x.b,x.d⟩
def stepD (t : Chart G) : Chart G :=
  ⟨-t.B,-t.A,-t.D,-t.C,-t.E⟩

theorem totalD (x : Labels G) : total (actD x) = total x := by
  simp only [total, actD]
  abel

theorem chartD (x : Labels G) (bal : total x = 0) :
    chart (actD x) = stepD (chart x) := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  simp only [total] at bal
  have ez : f = -(a+b+c+d+e) := by
    calc
      _ = a+b+c+d+e+f - (a+b+c+d+e) := by abel
      _ = _ := by rw [bal, zero_sub]
  subst f
  simp only [chart, actD, stepD]
  congr 1 <;> abel

def actH (x : Labels G) : Labels G := ⟨x.b,x.a,x.c,x.d,x.e,x.f⟩
def stepH (t : Chart G) : Chart G :=
  ⟨t.A,t.B,t.C,t.B+t.C-t.E,t.B+t.C-t.D⟩

theorem totalH (x : Labels G) : total (actH x) = total x := by
  simp only [total, actH]
  abel

theorem chartH (x : Labels G) (bal : total x = 0) :
    chart (actH x) = stepH (chart x) := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  simp only [total] at bal
  have ez : f = -(a+b+c+d+e) := by
    calc
      _ = a+b+c+d+e+f - (a+b+c+d+e) := by abel
      _ = _ := by rw [bal, zero_sub]
  subst f
  simp only [chart, actH, stepH]
  congr 1 <;> abel

structure Moves (W : Chart G → V) : Prop where
  useA : ∀ t, W (stepA t) = W t
  useB : ∀ t, W (stepB t) = W t
  useC : ∀ t, W (stepC t) = W t
  useD : ∀ t, W (stepD t) = W t
  useH : ∀ t, W (stepH t) = W t

variable {W : Chart G → V}

theorem Moves.keepA (h : Moves W) (x : Labels G) (bal : total x = 0) :
    W (chart (Six.actA x)) = W (chart x) := by rw [chartA x bal, h.useA]

theorem Moves.keepB (h : Moves W) (x : Labels G) (bal : total x = 0) :
    W (chart (Six.actB x)) = W (chart x) := by rw [chartB x bal, h.useB]

theorem Moves.keepC (h : Moves W) (x : Labels G) (bal : total x = 0) :
    W (chart (Six.actC x)) = W (chart x) := by rw [chartC x bal, h.useC]

theorem Moves.keepD (h : Moves W) (x : Labels G) (bal : total x = 0) :
    W (chart (Six.actD x)) = W (chart x) := by rw [chartD x bal, h.useD]

theorem Moves.keepH (h : Moves W) (x : Labels G) (bal : total x = 0) :
    W (chart (Six.actH x)) = W (chart x) := by rw [chartH x bal, h.useH]

theorem Moves.swap0 (h : Moves W) (x : Labels G) (bal : total x = 0) :
    W (chart ⟨x.b,x.a,x.c,x.d,x.e,x.f⟩) = W (chart x) := by
  change W (chart (actH x)) = _
  exact h.keepH _ bal

theorem Moves.swap1 (h : Moves W) (x : Labels G) (bal : total x = 0) :
    W (chart ⟨x.a,x.c,x.b,x.d,x.e,x.f⟩) = W (chart x) := by
  change W (chart (actC (actD (actB (actH (actD (actB (actC x)))))))) = _
  rw [h.keepC _ (by simp only [totalD, totalB, totalH, totalC, bal])]
  rw [h.keepD _ (by simp only [totalB, totalH, totalD, totalC, bal])]
  rw [h.keepB _ (by simp only [totalH, totalD, totalB, totalC, bal])]
  rw [h.keepH _ (by simp only [totalD, totalB, totalC, bal])]
  rw [h.keepD _ (by simp only [totalB, totalC, bal])]
  rw [h.keepB _ (by simp only [totalC, bal])]
  exact h.keepC _ bal

theorem Moves.swap2 (h : Moves W) (x : Labels G) (bal : total x = 0) :
    W (chart ⟨x.a,x.b,x.d,x.c,x.e,x.f⟩) = W (chart x) := by
  change W (chart (actB (actH (actB x)))) = _
  rw [h.keepB _ (by simp only [totalH, totalB, bal])]
  rw [h.keepH _ (by simp only [totalB, bal])]
  exact h.keepB _ bal

theorem Moves.swap3 (h : Moves W) (x : Labels G) (bal : total x = 0) :
    W (chart ⟨x.a,x.b,x.c,x.e,x.d,x.f⟩) = W (chart x) := by
  change W (chart (actH (actD (actB (actH (actD (actB (actH (actD (actB x)))))))))) = _
  rw [h.keepH _ (by simp only [totalD, totalB, totalH, bal])]
  rw [h.keepD _ (by simp only [totalB, totalH, totalD, bal])]
  rw [h.keepB _ (by simp only [totalH, totalD, totalB, bal])]
  rw [h.keepH _ (by simp only [totalD, totalB, totalH, bal])]
  rw [h.keepD _ (by simp only [totalB, totalH, totalD, bal])]
  rw [h.keepB _ (by simp only [totalH, totalD, totalB, bal])]
  rw [h.keepH _ (by simp only [totalD, totalB, bal])]
  rw [h.keepD _ (by simp only [totalB, bal])]
  exact h.keepB _ bal

theorem Moves.swap4 (h : Moves W) (x : Labels G) (bal : total x = 0) :
    W (chart ⟨x.a,x.b,x.c,x.d,x.f,x.e⟩) = W (chart x) := by
  change W (chart (actA (actB (actH (actB (actA x)))))) = _
  rw [h.keepA _ (by simp only [totalB, totalH, totalA, bal])]
  rw [h.keepB _ (by simp only [totalH, totalB, totalA, bal])]
  rw [h.keepH _ (by simp only [totalB, totalA, bal])]
  rw [h.keepB _ (by simp only [totalA, bal])]
  exact h.keepA _ bal

end BeilinsonSoule.Six
