import IncompletenessReal.Basic

structure Evidence (claim : Prop) : Type where
  out : claim

def witnessSemantics (environment : Nat → Neutral) : UnifiedRadialSyntax → Type
  | .truth => PUnit
  | .falsity => Empty
  | .conjunction left right =>
      witnessSemantics environment left × witnessSemantics environment right
  | .negation formula => witnessSemantics environment formula → Empty
  | .universal scope body =>
      ∀ value : Neutral, value < scope →
        witnessSemantics (extendUnifiedEnvironment environment value) body
  | .existential scope body =>
      Sigma fun bounded : { value : Neutral // value < scope } =>
        witnessSemantics (extendUnifiedEnvironment environment bounded.val) body
  | _ => PUnit

def probeInterprets (environment : Nat → Neutral) (formula : UnifiedRadialSyntax) : Prop :=
  Nonempty (witnessSemantics environment formula)

def typeSkeleton : UnifiedRadialSyntax → Type
  | .conjunction left right => typeSkeleton left × typeSkeleton right
  | .negation formula => typeSkeleton formula
  | .universal _ body => typeSkeleton body
  | .existential _ body => typeSkeleton body
  | _ => PUnit

def fuelProp : Nat → Prop
  | 0 => True
  | depth + 1 => fuelProp depth

def fuelType : Nat → Type
  | 0 => PUnit
  | depth + 1 => fuelType depth

def syntaxScore : UnifiedRadialSyntax → Nat
  | .conjunction left right => syntaxScore left + syntaxScore right + 1
  | .negation formula => syntaxScore formula + 1
  | .universal _ body => syntaxScore body + 1
  | .existential _ body => syntaxScore body + 1
  | _ => 1

mutual
  inductive Holds : (Nat → Neutral) → UnifiedRadialSyntax → Prop where
    | truth (environment) : Holds environment .truth
    | radialExpression (environment expression) :
        RadialTruth (radialQuantityOfMagnitude (radialVectorCount expression)) →
          Holds environment (.radialExpression expression)
    | radialDerivable (environment left right result) :
        radialArithmeticTruth
          (radialQuantityMagnitude (unifiedTermQuantity environment left))
          (radialQuantityMagnitude (unifiedTermQuantity environment right)) →
          Holds environment (.radialDerivable left right result)
    | equality (environment left right) :
        saySoEquality (unifiedTermQuantity environment left)
          (unifiedTermQuantity environment right) →
          Holds environment (.equality left right)
    | conjunction (environment left right) :
        Holds environment left → Holds environment right →
          Holds environment (.conjunction left right)
    | negation (environment formula) :
        Refutes environment formula → Holds environment (.negation formula)
    | universal (environment scope body) :
        (∀ value : Neutral, value < scope →
          Holds (extendUnifiedEnvironment environment value) body) →
          Holds environment (.universal scope body)
    | existential (environment scope body value) :
        value < scope → Holds (extendUnifiedEnvironment environment value) body →
          Holds environment (.existential scope body)
    | provable (environment code) :
        (∃ formula : UnifiedRadialSyntax,
          code = codeUnifiedRadialSyntax formula ∧ PROVSaySo formula) →
          Holds environment (.provable (.numeral code))
    | selfReference (environment) : Holds environment .selfReference
    | saySo (environment) : SaySo → Holds environment .saySo

  inductive Refutes : (Nat → Neutral) → UnifiedRadialSyntax → Prop where
    | falsity (environment) : Refutes environment .falsity
    | radialExpression (environment expression) :
        ¬ RadialTruth (radialQuantityOfMagnitude (radialVectorCount expression)) →
          Refutes environment (.radialExpression expression)
    | radialDerivable (environment left right result) :
        ¬ radialArithmeticTruth
          (radialQuantityMagnitude (unifiedTermQuantity environment left))
          (radialQuantityMagnitude (unifiedTermQuantity environment right)) →
          Refutes environment (.radialDerivable left right result)
    | equality (environment left right) :
        ¬ saySoEquality (unifiedTermQuantity environment left)
          (unifiedTermQuantity environment right) →
          Refutes environment (.equality left right)
    | conjunctionLeft (environment left right) :
        Refutes environment left → Holds environment right →
          Refutes environment (.conjunction left right)
    | conjunctionRight (environment left right) :
        Holds environment left → Refutes environment right →
          Refutes environment (.conjunction left right)
    | negation (environment formula) :
        Holds environment formula → Refutes environment (.negation formula)
    | universal (environment scope body value) :
        value < scope → Refutes (extendUnifiedEnvironment environment value) body →
          Refutes environment (.universal scope body)
    | existential (environment scope body) :
        (∀ value : Neutral, value < scope →
          Refutes (extendUnifiedEnvironment environment value) body) →
          Refutes environment (.existential scope body)
    | provableNumeral (environment code) :
        (¬ ∃ formula : UnifiedRadialSyntax,
          code = codeUnifiedRadialSyntax formula ∧ PROVSaySo formula) →
          Refutes environment (.provable (.numeral code))
    | provableOther (environment term) :
        (∀ code, term ≠ .numeral code) →
          Refutes environment (.provable term)
    | saySo (environment) : ¬ SaySo → Refutes environment .saySo
end

def fuelSyntax : Nat → (Nat → Neutral) → UnifiedRadialSyntax → Prop
  | 0 => fun _ _ => False
  | remaining + 1 => fun environment formula =>
      match formula with
      | .truth => True
      | .falsity => False
      | .conjunction left right =>
          fuelSyntax remaining environment left ∧ fuelSyntax remaining environment right
      | .negation formula => ¬ fuelSyntax remaining environment formula
      | .universal scope body =>
          ∀ value : Neutral, value < scope →
            fuelSyntax remaining (extendUnifiedEnvironment environment value) body
      | .existential scope body =>
          ∃ value : Neutral, value < scope ∧
            fuelSyntax remaining (extendUnifiedEnvironment environment value) body
      | .provable (.numeral code) =>
          ∃ formula : UnifiedRadialSyntax,
            code = codeUnifiedRadialSyntax formula ∧ PROVSaySo formula
      | .provable _ => False
      | _ => True

#print axioms witnessSemantics
#print axioms probeInterprets
#print axioms typeSkeleton
#print axioms fuelProp
#print axioms fuelType
#print axioms syntaxScore
#print axioms Holds
#print axioms Refutes
#print axioms fuelSyntax
