(* BSIM7_423.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 423) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30546127050 ops=806803 p=12 *)
Lemma bsim_423_00 : halts (TM_from_str "1RB1LD_1RC0RC_0RD0RB_1LE0RF_0RF---_0LA0LG_1LF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806819). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30545777461 ops=806803 p=12 *)
Lemma bsim_423_01 : halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806819). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30545777462 ops=806803 p=12 *)
Lemma bsim_423_02 : halts (TM_from_str "1RB1RA_1RC---_0RD0RG_0LE0RF_1LF1RE_0LA0LE_1RC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806819). vm_cast_no_check (eq_refl (Some true)). Qed.
