(* BSIM7_425.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30545777461 ops=806803 p=12 *)
Lemma bsim_425_00 : halts (TM_from_str "1RB1RG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806819). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30546127052 ops=806807 p=12 *)
Lemma bsim_425_01 : halts (TM_from_str "1RB0LB_1RC0RC_0RD0RB_1RE0RF_0LF---_0LA0LG_1LF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806823). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30546127050 ops=806807 p=12 *)
Lemma bsim_425_02 : halts (TM_from_str "1RB0RD_1RC0RC_0RD0RB_1RE0RF_0LF---_0LA0LG_1LF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806823). vm_cast_no_check (eq_refl (Some true)). Qed.
