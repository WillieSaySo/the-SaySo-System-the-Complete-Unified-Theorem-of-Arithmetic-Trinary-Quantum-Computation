import IncompletenessReal

inductive BFm where
  | tt
  | ff
  | eq (a b : OperationalValue)
  | neg (f : BFm)
  | and (f g : BFm)
  | all (n : Nat) (body : Nat → BFm)
  | ex (n : Nat) (body : Nat → BFm)

def BTr : BFm → Prop
  | .tt => True
  | .ff => False
  | .eq a b => a = b
  | .neg f => ¬ BTr f
  | .and f g => BTr f ∧ BTr g
  | .all n body => ∀ k, k < n → BTr (body k)
  | .ex n body => ∃ k, k < n ∧ BTr (body k)

def mag (e : Nat → Neutral) (t : UnifiedRadialTerm) : Nat :=
  radialQuantityMagnitude (unifiedTermQuantity e t)

-- Translation of the project's syntax into biconditional-style equation instances.
def tr : (Nat → Neutral) → UnifiedRadialSyntax → BFm
  | _, .truth => .tt
  | _, .falsity => .ff
  | _, .radialExpression _ => .tt
  | _, .radialDerivable _ _ _ => .tt
  | e, .equality l r => .eq (.positive (mag e l)) (.positive (mag e r))
  | e, .conjunction a b => .and (tr e a) (tr e b)
  | e, .negation f => .neg (tr e f)
  | e, .universal sc b => .all sc (fun v => tr (extendUnifiedEnvironment e v) b)
  | e, .existential sc b => .ex sc (fun v => tr (extendUnifiedEnvironment e v) b)
  | _, _ => .tt

def Fr : UnifiedRadialSyntax → Prop
  | .provable _ => False
  | .selfReference => False
  | .saySo => False
  | .conjunction a b => Fr a ∧ Fr b
  | .negation f => Fr f
  | .universal _ b => Fr b
  | .existential _ b => Fr b
  | _ => True

theorem sem_eq (ql qr : RadialQuantity) :
    saySoEquality ql qr ↔ radialQuantityMagnitude ql = radialQuantityMagnitude qr := by
  unfold saySoEquality completeRadialExpressionOf
  have hl : instantiateUnit ql = ql := (radial_quantity_is_its_least_unit_conjunction ql).symm
  rw [hl]
  constructor
  · intro h
    rcases h with h | h <;> rw [h]
  · intro h
    exact Or.inl (radial_quantities_equal_of_equal_magnitude qr ql h.symm)

theorem bridge_sound (f : UnifiedRadialSyntax) :
    Fr f → ∀ e, (saySoInterprets e f → BTr (tr e f)) ∧
      (saySoRefutes e f → ¬ BTr (tr e f)) := by
  induction f with
  | truth =>
    intro _ e
    exact ⟨fun _ => trivial, (fun h => by cases h)⟩
  | falsity =>
    intro _ e
    exact ⟨(fun h => by cases h), fun _ h => h⟩
  | radialExpression x =>
    intro _ e
    refine ⟨fun _ => trivial, fun h _ => ?_⟩
    cases h with
    | radialExpression _ _ n => exact n (radial_quantity_is_its_least_unit_conjunction _)
  | radialDerivable l r s =>
    intro _ e
    refine ⟨fun _ => trivial, fun h _ => ?_⟩
    cases h with
    | radialDerivable _ _ _ _ n =>
      exact n (every_completed_unit_comparison_has_radial_arithmetic_truth _ _)
  | equality l r =>
    intro _ e
    constructor
    · intro h
      cases h with
      | equality _ _ _ q => exact congrArg OperationalValue.positive ((sem_eq _ _).1 q)
    · intro h t
      cases h with
      | equality _ _ _ n =>
        apply n
        apply (sem_eq _ _).2
        have : OperationalValue.positive (mag e l) = OperationalValue.positive (mag e r) := t
        injection this
  | conjunction a b iha ihb =>
    intro hf e
    constructor
    · intro h
      cases h with
      | conjunction _ _ _ ha hb => exact ⟨(iha hf.1 e).1 ha, (ihb hf.2 e).1 hb⟩
    · intro h
      cases h with
      | conjunctionLeft _ _ _ ra _ => exact fun t => (iha hf.1 e).2 ra t.1
      | conjunctionRight _ _ _ _ rb => exact fun t => (ihb hf.2 e).2 rb t.2
  | negation g ih =>
    intro hf e
    constructor
    · intro h
      cases h with
      | negation _ _ r => exact (ih hf e).2 r
    · intro h
      cases h with
      | negation _ _ i => exact fun hn => hn ((ih hf e).1 i)
  | universal sc body ih =>
    intro hf e
    constructor
    · intro h
      cases h with
      | universal _ _ _ hall =>
        exact fun k hk => (ih hf (extendUnifiedEnvironment e k)).1 (hall k hk)
    · intro h
      cases h with
      | universal _ _ _ v hv r =>
        exact fun hall => (ih hf (extendUnifiedEnvironment e v)).2 r (hall v hv)
  | existential sc body ih =>
    intro hf e
    constructor
    · intro h
      cases h with
      | existential _ _ _ v hv i =>
        exact ⟨v, hv, (ih hf (extendUnifiedEnvironment e v)).1 i⟩
    · intro h
      cases h with
      | existential _ _ _ hall =>
        exact fun ⟨v, hv, t⟩ => (ih hf (extendUnifiedEnvironment e v)).2 (hall v hv) t
  | provable t => intro hf; exact hf.elim
  | selfReference => intro hf; exact hf.elim
  | saySo => intro hf; exact hf.elim

-- Where the project's semantics is silent, the equation-instance reading decides.
theorem gap_verdict (e : Nat → Neutral) :
    ¬ BTr (tr e (.conjunction .falsity .falsity)) ∧
      BTr (tr e (.negation (.conjunction .falsity .falsity))) := by
  refine ⟨fun h => h.1, ?_⟩
  intro h
  exact h.1

#print axioms bridge_sound
#print axioms gap_verdict
