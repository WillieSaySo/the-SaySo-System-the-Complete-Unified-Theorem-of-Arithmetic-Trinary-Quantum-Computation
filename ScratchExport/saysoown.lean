import IncompletenessReal

-- Mini language where `own` reads the code (neutral number scope) of the enclosing sentence.
inductive T where
  | num (n : Nat)
  | own

inductive F where
  | tt
  | ff
  | neg (f : F)
  | prov (t : T)

def cT : T → Nat
  | .num n => 2 * n
  | .own => 1

def cF : F → Nat
  | .tt => 0
  | .ff => 1
  | .neg f => 2 + 4 * cF f
  | .prov t => 3 + 4 * cT t

theorem cT_inj (a b : T) (h : cT a = cT b) : a = b := by
  cases a <;> cases b <;> simp only [cT] at h <;> first | omega | (congr 1; omega) | rfl

theorem cF_inj : ∀ f g : F, cF f = cF g → f = g := by
  intro f
  induction f with
  | tt => intro g h; cases g <;> simp only [cF] at h <;> first | rfl | omega
  | ff => intro g h; cases g <;> simp only [cF] at h <;> first | rfl | omega
  | neg f ih =>
    intro g h
    cases g <;> simp only [cF] at h <;> try omega
    rename_i g'
    rw [ih g' (by omega)]
  | prov t =>
    intro g h
    cases g <;> simp only [cF] at h <;> try omega
    rename_i t'
    rw [cT_inj t t' (by omega)]

def evT (ctx : Nat) : T → Nat
  | .num n => n
  | .own => ctx

def sat (Der : F → Prop) (ctx : Nat) : F → Prop
  | .tt => True
  | .ff => False
  | .neg f => ¬ sat Der ctx f
  | .prov t => ∃ φ, cF φ = evT ctx t ∧ Der φ

def Tru (Der : F → Prop) (φ : F) : Prop := sat Der (cF φ) φ

def G : F := .neg (.prov .own)

-- (A) With a sound, derivation-based Prov, G is true and underivable.
theorem own_incomplete (Der : F → Prop) (sound : ∀ φ, Der φ → Tru Der φ) :
    ¬ Der G ∧ Tru Der G := by
  have h1 : ¬ Der G := fun d =>
    (sound G d : ¬ ∃ φ, cF φ = cF G ∧ Der φ) ⟨G, rfl, d⟩
  refine ⟨h1, ?_⟩
  show ¬ ∃ φ, cF φ = cF G ∧ Der φ
  rintro ⟨φ, hφ, d⟩
  have : φ = G := cF_inj _ _ hφ
  subst this
  exact h1 d

-- (B) With Prov read as truth, G is the liar: no bivalent truth predicate exists.
theorem liar (Tf : F → Prop) (h : Tf G ↔ ¬ ∃ φ, cF φ = cF G ∧ Tf φ) : False := by
  by_cases hg : Tf G
  · exact h.1 hg ⟨G, rfl, hg⟩
  · apply hg
    apply h.2
    rintro ⟨φ, hφ, t⟩
    have : φ = G := cF_inj _ _ hφ
    subst this
    exact hg t

#print axioms own_incomplete
#print axioms liar
