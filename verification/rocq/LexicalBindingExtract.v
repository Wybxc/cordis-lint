From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt.
From Corelib Require Import SpecFloat.
Require Import LexicalBindingFrames.

Module LexicalWire.
Definition initial := LexicalBindingFrames.LexicalFrames.initial.
Definition step := LexicalBindingFrames.LexicalFrames.next.
Definition enter_root := LexicalBindingFrames.LexicalFrames.EnterRoot.
Definition enter_block := LexicalBindingFrames.LexicalFrames.EnterBlock.
Definition capture := LexicalBindingFrames.LexicalFrames.Capture.
Definition invoke := LexicalBindingFrames.LexicalFrames.Invoke.
Definition initialize := LexicalBindingFrames.LexicalFrames.Initialize.
Definition leave := LexicalBindingFrames.LexicalFrames.Leave.
Definition read_value := LexicalBindingFrames.LexicalFrames.ReadValue.
Definition read_tdz := LexicalBindingFrames.LexicalFrames.ReadTDZ.
Definition read_missing := LexicalBindingFrames.LexicalFrames.ReadMissing.

Definition number sign mantissa exponent :=
  LexicalBindingFrames.LexicalFrames.Numeric (S754_finite sign mantissa exponent).
Definition infinity sign := LexicalBindingFrames.LexicalFrames.Numeric (S754_infinity sign).
Definition zero := LexicalBindingFrames.LexicalFrames.numeric_zero.
Definition nan := LexicalBindingFrames.LexicalFrames.numeric_nan.
Definition boolean := LexicalBindingFrames.LexicalFrames.Boolean.
Definition undefined := LexicalBindingFrames.LexicalFrames.Undefined.
Definition opaque := LexicalBindingFrames.LexicalFrames.Opaque.
Definition closure_reference := LexicalBindingFrames.LexicalFrames.ClosureReference.

Definition check_is_number id slot defining negated answer :=
  let probe := PrimitiveGuardSummary.GuardSummary.IsNumber slot in
  LexicalBindingFrames.LexicalFrames.CheckProbe id defining probe negated answer.

Definition operator_code code :=
  match code with
  | 0 => Some PrimitiveGuardSummary.GuardSummary.Less
  | 1 => Some PrimitiveGuardSummary.GuardSummary.LessEqual
  | 2 => Some PrimitiveGuardSummary.GuardSummary.Greater
  | 3 => Some PrimitiveGuardSummary.GuardSummary.GreaterEqual
  | 4 => Some PrimitiveGuardSummary.GuardSummary.StrictEqual
  | 5 => Some PrimitiveGuardSummary.GuardSummary.StrictNotEqual
  | _ => None
  end.

Definition check_order id slot defining pivot code reversed negated answer :=
  match pivot, operator_code code with
  | LexicalBindingFrames.LexicalFrames.Numeric number, Some operator =>
      let probe := PrimitiveGuardSummary.GuardSummary.NumericOrder slot number operator reversed in
      Some (LexicalBindingFrames.LexicalFrames.CheckProbe id defining probe negated answer)
  | _, _ => None
  end.
End LexicalWire.

Extraction Language OCaml.
Extraction "lexical_reference.ml"
  LexicalWire.initial LexicalWire.step LexicalWire.enter_root LexicalWire.enter_block
  LexicalWire.capture LexicalWire.invoke LexicalWire.initialize LexicalWire.leave
  LexicalWire.read_value LexicalWire.read_tdz LexicalWire.read_missing
  LexicalWire.number LexicalWire.infinity LexicalWire.zero LexicalWire.nan
  LexicalWire.boolean LexicalWire.undefined LexicalWire.opaque LexicalWire.closure_reference
  LexicalWire.check_is_number LexicalWire.check_order.
