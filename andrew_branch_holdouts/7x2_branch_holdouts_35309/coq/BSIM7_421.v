(* BSIM7_421.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 421) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30545777461 ops=806803 p=12 *)
Lemma bsim_421_00 : halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806819). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30545777462 ops=806803 p=12 *)
Lemma bsim_421_01 : halts (TM_from_str "1RB0RA_1RC---_0RD0RG_0LE0RF_1LF1RE_0LA0LE_1RC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806819). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30545777461 ops=806803 p=12 *)
Lemma bsim_421_02 : halts (TM_from_str "1RB0RG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806819). vm_cast_no_check (eq_refl (Some true)). Qed.
