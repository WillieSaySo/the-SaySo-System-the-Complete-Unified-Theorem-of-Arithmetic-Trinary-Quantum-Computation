import IncompletenessReal.Basic

def interpreterSkeleton (environment : Nat → Neutral) : UnifiedRadialSyntax → Prop
  | .truth => True
  | .falsity => False
  | .radialExpression _ => True
  | .radialDerivable _ _ _ => True
  | .equality _ _ => True
  | .conjunction _ _ => True
  | .negation _ => True
  | .universal _ _ => True
  | .existential _ _ => True
  | .provable _ => True
  | .selfReference => True
  | .saySo => True

def interpreterNonrecursive (environment : Nat → Neutral) : UnifiedRadialSyntax → Prop
  | .truth => True
  | .falsity => False
  | .radialExpression expression =>
      RadialTruth (radialQuantityOfMagnitude (radialVectorCount expression))
  | .radialDerivable left right _ =>
      radialArithmeticTruth
        (radialQuantityMagnitude (unifiedTermQuantity environment left))
        (radialQuantityMagnitude (unifiedTermQuantity environment right))
  | .equality left right =>
      saySoEquality (unifiedTermQuantity environment left)
        (unifiedTermQuantity environment right)
  | .conjunction _ _ => True
  | .negation _ => True
  | .universal _ _ => True
  | .existential _ _ => True
  | .provable (.numeral code) =>
      ∃ formula : UnifiedRadialSyntax,
        code = codeUnifiedRadialSyntax formula ∧ PROVSaySo formula
  | .provable _ => False
  | .selfReference => True
  | .saySo => SaySo

def interpreterRadialBranches (environment : Nat → Neutral) : UnifiedRadialSyntax → Prop
  | .radialExpression expression =>
      RadialTruth (radialQuantityOfMagnitude (radialVectorCount expression))
  | .radialDerivable left right _ =>
      radialArithmeticTruth
        (radialQuantityMagnitude (unifiedTermQuantity environment left))
        (radialQuantityMagnitude (unifiedTermQuantity environment right))
  | .equality left right =>
      saySoEquality (unifiedTermQuantity environment left)
        (unifiedTermQuantity environment right)
  | .saySo => SaySo
  | _ => True

def interpreterProvableBranch : UnifiedRadialSyntax → Prop
  | .provable (.numeral code) =>
      ∃ formula : UnifiedRadialSyntax,
        code = codeUnifiedRadialSyntax formula ∧ PROVSaySo formula
  | .provable _ => False
  | _ => True

def interpreterRecursiveConjunction (environment : Nat → Neutral) : UnifiedRadialSyntax → Prop
  | .conjunction left right =>
      interpreterRecursiveConjunction environment left ∧
        interpreterRecursiveConjunction environment right
  | .negation formula => interpreterRecursiveConjunction environment formula
  | .universal _ body => interpreterRecursiveConjunction environment body
  | .existential _ body => interpreterRecursiveConjunction environment body
  | _ => True

def interpreterRecursiveNegation (environment : Nat → Neutral) : UnifiedRadialSyntax → Prop
  | .conjunction left right =>
      interpreterRecursiveNegation environment left ∧
        interpreterRecursiveNegation environment right
  | .negation formula => ¬ interpreterRecursiveNegation environment formula
  | .universal _ body => interpreterRecursiveNegation environment body
  | .existential _ body => interpreterRecursiveNegation environment body
  | _ => True

def interpreterRecursiveQuantifiers (environment : Nat → Neutral) : UnifiedRadialSyntax → Prop
  | .conjunction left right =>
      interpreterRecursiveQuantifiers environment left ∧
        interpreterRecursiveQuantifiers environment right
  | .negation formula => interpreterRecursiveQuantifiers environment formula
  | .universal scope body =>
      ∀ value : Neutral, value < scope →
        interpreterRecursiveQuantifiers (extendUnifiedEnvironment environment value) body
  | .existential scope body =>
      ∃ value : Neutral, value < scope ∧
        interpreterRecursiveQuantifiers (extendUnifiedEnvironment environment value) body
  | _ => True

#print axioms interpreterSkeleton
#print axioms interpreterNonrecursive
#print axioms interpreterRadialBranches
#print axioms interpreterProvableBranch
#print axioms interpreterRecursiveConjunction
#print axioms interpreterRecursiveNegation
#print axioms interpreterRecursiveQuantifiers
