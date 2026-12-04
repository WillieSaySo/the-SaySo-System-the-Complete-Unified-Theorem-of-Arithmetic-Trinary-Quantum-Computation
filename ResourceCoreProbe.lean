import IncompletenessReal.Basic

def resourceConjunctionExplicit
    (leftValue rightValue : OperationalValue) : OperationalValue :=
  match leftValue, rightValue with
  | .positive leftMagnitude, .positive rightMagnitude =>
      .positive (composedUnitCount leftMagnitude rightMagnitude)
  | .negative leftMagnitude, .negative rightMagnitude =>
      .negative (composedUnitCount leftMagnitude rightMagnitude)
  | .positive leftMagnitude, .negative rightMagnitude =>
      inheritedOpposedValue leftMagnitude rightMagnitude
  | .negative leftMagnitude, .positive rightMagnitude =>
      inheritedOpposedValue rightMagnitude leftMagnitude
  | .superposed leftMagnitude, .superposed rightMagnitude =>
      .superposed (composedUnitCount leftMagnitude rightMagnitude)
  | .terminalZero, _ => .terminalZero
  | _, .terminalZero => .terminalZero
  | _, _ => .superposed 1

def positiveResourceConjunction (left right : Neutral) : OperationalValue :=
  .positive (composedUnitCount left right)

def operationalValueConstant (_ : OperationalValue) : OperationalValue :=
    .superposed 1

def operationalValueIdentity : OperationalValue → OperationalValue
    | .positive magnitude => .positive magnitude
    | .negative magnitude => .negative magnitude
    | .superposed magnitude => .superposed magnitude
    | .nullifiedZero => .nullifiedZero
    | .voidedZero => .voidedZero
    | .terminalZero => .terminalZero

theorem positive_resource_conjunction_is_explicit (left right : Neutral) :
    resourceConjunctionExplicit (.positive left) (.positive right) =
      positiveResourceConjunction left right := by
  rfl

def resourceConjunctionNested
    (leftValue rightValue : OperationalValue) : OperationalValue :=
  match leftValue with
  | .positive leftMagnitude =>
      match rightValue with
      | .positive rightMagnitude => .positive (composedUnitCount leftMagnitude rightMagnitude)
      | .negative rightMagnitude => inheritedOpposedValue leftMagnitude rightMagnitude
      | .superposed _ => .superposed 1
      | .nullifiedZero => .superposed 1
      | .voidedZero => .superposed 1
      | .terminalZero => .terminalZero
  | .negative leftMagnitude =>
      match rightValue with
      | .positive rightMagnitude => inheritedOpposedValue rightMagnitude leftMagnitude
      | .negative rightMagnitude => .negative (composedUnitCount leftMagnitude rightMagnitude)
      | .superposed _ => .superposed 1
      | .nullifiedZero => .superposed 1
      | .voidedZero => .superposed 1
      | .terminalZero => .terminalZero
  | .superposed leftMagnitude =>
      match rightValue with
      | .positive _ => .superposed 1
      | .negative _ => .superposed 1
      | .superposed rightMagnitude => .superposed (composedUnitCount leftMagnitude rightMagnitude)
      | .nullifiedZero => .superposed 1
      | .voidedZero => .superposed 1
      | .terminalZero => .terminalZero
  | .nullifiedZero =>
      match rightValue with
      | .positive _ => .superposed 1
      | .negative _ => .superposed 1
      | .superposed _ => .superposed 1
      | .nullifiedZero => .superposed 1
      | .voidedZero => .superposed 1
      | .terminalZero => .terminalZero
  | .voidedZero =>
      match rightValue with
      | .positive _ => .superposed 1
      | .negative _ => .superposed 1
      | .superposed _ => .superposed 1
      | .nullifiedZero => .superposed 1
      | .voidedZero => .superposed 1
      | .terminalZero => .terminalZero
  | .terminalZero => .terminalZero

def positiveOnlyConjunction
        (leftValue rightValue : OperationalValue) : OperationalValue :=
    match leftValue with
    | .positive leftMagnitude =>
            match rightValue with
            | .positive rightMagnitude => .positive (composedUnitCount leftMagnitude rightMagnitude)
            | _ => .superposed 1
    | _ => .superposed 1

def opposedOnlyConjunction
        (leftValue rightValue : OperationalValue) : OperationalValue :=
    match leftValue with
    | .positive leftMagnitude =>
            match rightValue with
            | .negative rightMagnitude => inheritedOpposedValue leftMagnitude rightMagnitude
            | _ => .superposed 1
    | _ => .superposed 1

theorem positive_resource_conjunction_is_nested (left right : Neutral) :
    resourceConjunctionNested (.positive left) (.positive right) =
      positiveResourceConjunction left right := by
  rfl

#print axioms resourceConjunctionExplicit
#print axioms resourceConjunctionNested
#print axioms positiveResourceConjunction
#print axioms operationalValueConstant
#print axioms operationalValueIdentity
#print axioms positiveOnlyConjunction
#print axioms opposedOnlyConjunction
#print axioms positive_resource_conjunction_is_explicit
#print axioms positive_resource_conjunction_is_nested