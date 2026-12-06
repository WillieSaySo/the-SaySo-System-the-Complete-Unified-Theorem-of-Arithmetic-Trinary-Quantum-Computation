import IncompletenessReal

/-! Scratch: injective enumeration and substitution for UnifiedRadialSyntax. -/

namespace Scratch

-- Szudzik pairing
def pr (a b : Nat) : Nat := if a < b then b * b + a else a * a + a + b

theorem sq_key (m n p q : Nat) (hmn : m < n) (h : m * m + p = n * n + q)
    (hp : p < 2 * m + 1) : False := by
  have h1 : (m + 1) * (m + 1) ≤ n * n := Nat.mul_self_le_mul_self hmn
  have h2 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    generalize m * m = X
    omega
  generalize m * m = X at h h1 h2
  generalize n * n = Y at h h1 h2
  omega

theorem sq_inj {m n p q : Nat} (h : m * m + p = n * n + q) (hp : p < 2 * m + 1)
    (hq : q < 2 * n + 1) : m = n ∧ p = q := by
  rcases Nat.lt_trichotomy m n with h1 | h1 | h1
  · exact (sq_key m n p q h1 h hp).elim
  · subst h1
    exact ⟨rfl, Nat.add_left_cancel h⟩
  · exact (sq_key n m q p h1 h.symm hq).elim

theorem pr_inj {a b c d : Nat} (h : pr a b = pr c d) : a = c ∧ b = d := by
  unfold pr at h
  split at h <;> split at h
  · rename_i h1 h2
    obtain ⟨e1, e2⟩ := sq_inj (m := b) (n := d) (p := a) (q := c) h (by omega) (by omega)
    omega
  · rename_i h1 h2
    obtain ⟨e1, e2⟩ := sq_inj (m := b) (n := c) (p := a) (q := c + d)
      (by rw [← Nat.add_assoc]; exact h) (by omega) (by omega)
    omega
  · rename_i h1 h2
    obtain ⟨e1, e2⟩ := sq_inj (m := a) (n := d) (p := a + b) (q := c)
      (by rw [Nat.add_assoc] at h; exact h) (by omega) (by omega)
    omega
  · rename_i h1 h2
    obtain ⟨e1, e2⟩ := sq_inj (m := a) (n := c) (p := a + b) (q := c + d)
      (by rw [Nat.add_assoc, Nat.add_assoc] at h; exact h) (by omega) (by omega)
    omega

-- Tagged codes: tag + K * body; tags are distinct mod K.
def cPol : Polarity → Nat
  | .positive => 0
  | .negative => 1

def cRT : RadialTerm → Nat
  | .unit => 0
  | .conjunction l r => 1 + 3 * pr (cRT l) (cRT r)
  | .inverse t => 2 + 3 * cRT t

def cRE : RadialExpression → Nat
  | .neutral q => 4 * q
  | .directed p q => 1 + 4 * pr (cPol p) q
  | .superposed q => 2 + 4 * q
  | .conjunction l r => 3 + 4 * pr (cRE l) (cRE r)

def cT : UnifiedRadialTerm → Nat
  | .variable i => 3 * i
  | .numeral v => 1 + 3 * v
  | .radial t => 2 + 3 * cRT t

def icode : UnifiedRadialSyntax → Nat
  | .truth => 0
  | .falsity => 1
  | .radialExpression e => 2 + 12 * cRE e
  | .radialDerivable l r s => 3 + 12 * pr (cT l) (pr (cT r) (cT s))
  | .equality l r => 4 + 12 * pr (cT l) (cT r)
  | .conjunction l r => 5 + 12 * pr (icode l) (icode r)
  | .negation f => 6 + 12 * icode f
  | .universal sc b => 7 + 12 * pr sc (icode b)
  | .existential sc b => 8 + 12 * pr sc (icode b)
  | .provable t => 9 + 12 * cT t
  | .selfReference => 10
  | .saySo => 11

theorem cPol_inj : ∀ a b : Polarity, cPol a = cPol b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp only [cPol] at h <;> first | rfl | omega

theorem cRT_inj : ∀ a b : RadialTerm, cRT a = cRT b → a = b := by
  intro a
  induction a with
  | unit => intro b h; cases b <;> simp only [cRT] at h <;> first | rfl | omega
  | conjunction l r ihl ihr =>
    intro b h
    cases b <;> simp only [cRT] at h <;> try omega
    rename_i l' r'
    have h1 : pr (cRT l) (cRT r) = pr (cRT l') (cRT r') := by omega
    obtain ⟨e1, e2⟩ := pr_inj h1
    rw [ihl _ e1, ihr _ e2]
  | inverse t ih =>
    intro b h
    cases b <;> simp only [cRT] at h <;> try omega
    rename_i t'
    rw [ih t' (by omega)]

theorem cRE_inj : ∀ a b : RadialExpression, cRE a = cRE b → a = b := by
  intro a
  induction a with
  | neutral q =>
    intro b h
    rcases b with q' | ⟨p', q'⟩ | q' | ⟨l', r'⟩ <;> simp only [cRE] at h <;> try omega
    have e : q = q' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h
    rw [e]
  | directed p q =>
    intro b h
    cases b <;> simp only [cRE] at h <;> try omega
    rename_i p' q'
    have h1 : pr (cPol p) q = pr (cPol p') q' := by omega
    obtain ⟨e1, e2⟩ := pr_inj h1
    rw [cPol_inj _ _ e1, e2]
  | superposed q =>
    intro b h
    rcases b with q' | ⟨p', q'⟩ | q' | ⟨l', r'⟩ <;> simp only [cRE] at h <;> try omega
    have e : q = q' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (Nat.add_left_cancel h)
    rw [e]
  | conjunction l r ihl ihr =>
    intro b h
    cases b <;> simp only [cRE] at h <;> try omega
    rename_i l' r'
    have h1 : pr (cRE l) (cRE r) = pr (cRE l') (cRE r') := by omega
    obtain ⟨e1, e2⟩ := pr_inj h1
    rw [ihl _ e1, ihr _ e2]

theorem cT_inj : ∀ a b : UnifiedRadialTerm, cT a = cT b → a = b := by
  intro a b h
  rcases a with i | v | s <;> rcases b with j | w | t <;> simp only [cT] at h <;> try omega
  · rw [show i = j by omega]
  · have e : v = w := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (Nat.add_left_cancel h)
    rw [e]
  · rw [cRT_inj s t (by omega)]

theorem icode_inj : ∀ a b : UnifiedRadialSyntax, icode a = icode b → a = b := by
  intro a
  induction a with
  | truth => intro b h; cases b <;> simp only [icode] at h <;> first | rfl | omega
  | falsity => intro b h; cases b <;> simp only [icode] at h <;> first | rfl | omega
  | radialExpression e =>
    intro b h
    cases b <;> simp only [icode] at h <;> try omega
    rename_i e'
    rw [cRE_inj e e' (by omega)]
  | radialDerivable l r s =>
    intro b h
    cases b <;> simp only [icode] at h <;> try omega
    rename_i l' r' s'
    have h1 : pr (cT l) (pr (cT r) (cT s)) = pr (cT l') (pr (cT r') (cT s')) := by omega
    obtain ⟨e1, e2⟩ := pr_inj h1
    obtain ⟨e3, e4⟩ := pr_inj e2
    rw [cT_inj _ _ e1, cT_inj _ _ e3, cT_inj _ _ e4]
  | equality l r =>
    intro b h
    cases b <;> simp only [icode] at h <;> try omega
    rename_i l' r'
    have h1 : pr (cT l) (cT r) = pr (cT l') (cT r') := by omega
    obtain ⟨e1, e2⟩ := pr_inj h1
    rw [cT_inj _ _ e1, cT_inj _ _ e2]
  | conjunction l r ihl ihr =>
    intro b h
    cases b <;> simp only [icode] at h <;> try omega
    rename_i l' r'
    have h1 : pr (icode l) (icode r) = pr (icode l') (icode r') := by omega
    obtain ⟨e1, e2⟩ := pr_inj h1
    rw [ihl _ e1, ihr _ e2]
  | negation f ih =>
    intro b h
    cases b <;> simp only [icode] at h <;> try omega
    rename_i f'
    rw [ih f' (by omega)]
  | universal sc body ih =>
    intro b h
    cases b <;> simp only [icode] at h <;> try omega
    rename_i sc' body'
    have h1 : pr sc (icode body) = pr sc' (icode body') := by omega
    obtain ⟨e1, e2⟩ := pr_inj h1
    rw [e1, ih _ e2]
  | existential sc body ih =>
    intro b h
    cases b <;> simp only [icode] at h <;> try omega
    rename_i sc' body'
    have h1 : pr sc (icode body) = pr sc' (icode body') := by omega
    obtain ⟨e1, e2⟩ := pr_inj h1
    rw [e1, ih _ e2]
  | provable t =>
    intro b h
    cases b <;> simp only [icode] at h <;> try omega
    rename_i t'
    rw [cT_inj t t' (by omega)]
  | selfReference => intro b h; cases b <;> simp only [icode] at h <;> first | rfl | omega
  | saySo => intro b h; cases b <;> simp only [icode] at h <;> first | rfl | omega

-- Substitution of the numeral `c` for free variable `k` (de Bruijn; binders shift k).
def sT (k c : Nat) : UnifiedRadialTerm → UnifiedRadialTerm
  | .variable i => if i = k then .numeral c else .variable i
  | t => t

def sS (k c : Nat) : UnifiedRadialSyntax → UnifiedRadialSyntax
  | .radialDerivable l r s => .radialDerivable (sT k c l) (sT k c r) (sT k c s)
  | .equality l r => .equality (sT k c l) (sT k c r)
  | .conjunction l r => .conjunction (sS k c l) (sS k c r)
  | .negation f => .negation (sS k c f)
  | .universal sc b => .universal sc (sS (k + 1) c b)
  | .existential sc b => .existential sc (sS (k + 1) c b)
  | .provable t => .provable (sT k c t)
  | f => f

def diag (f : UnifiedRadialSyntax) : UnifiedRadialSyntax := sS 0 (icode f) f

-- Graph of the diagonal map on codes; functional because icode is injective.
def DiagGraph (n m : Nat) : Prop := ∃ f, n = icode f ∧ m = icode (diag f)

theorem diag_graph_functional {n m m' : Nat} (h : DiagGraph n m) (h' : DiagGraph n m') :
    m = m' := by
  obtain ⟨f, hf, hm⟩ := h
  obtain ⟨g, hg, hm'⟩ := h'
  have : f = g := icode_inj _ _ (hf.symm.trans hg)
  subst this
  rw [hm, hm']

def template : UnifiedRadialSyntax := .negation (.provable (.variable 0))

theorem diag_template :
    diag template = .negation (.provable (.numeral (icode template))) := rfl

-- The project's collision, and its absence here.
theorem icode_distinct :
    icode (.negation .falsity) ≠ icode (.radialExpression (.neutral 5)) := by decide

-- A sentence of the form ¬provable(numeral m) never has code m.
theorem no_literal_quine (m : Nat) :
    icode (.negation (.provable (.numeral m))) ≠ m := by
  simp only [icode, cT]
  omega

theorem diag_template_not_self : icode (diag template) ≠ icode template := by
  intro h
  exact absurd (icode_inj _ _ h) (by decide)

#eval icode template
#eval icode (diag template)

end Scratch
