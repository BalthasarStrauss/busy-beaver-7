(* BSIM7_177.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 177) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30545777462 ops=806803 p=12 *)
Lemma bsim_177_00 : halts (TM_from_str "1RB0RG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806819). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30545777463 ops=806803 p=12 *)
Lemma bsim_177_01 : halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806819). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30545777462 ops=806803 p=12 *)
Lemma bsim_177_02 : halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806819). vm_cast_no_check (eq_refl (Some true)). Qed.
