(* BSIM7_629.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68630453896400 ops=20312978 p=12 *)
Lemma bsim_629_00 : halts (TM_from_str "1RB1RA_1RC0LD_1LB0RG_0LC1LE_0LF0LB_1LD---_0RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20312994). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27805820726708 ops=20456449 p=12 *)
Lemma bsim_629_01 : halts (TM_from_str "1RB0LD_1RC0LB_0RD0RG_1LE0RA_1LF0LE_1RD1RF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20456465). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26655634307372 ops=20589546 p=10 *)
Lemma bsim_629_02 : halts (TM_from_str "1RB1LE_1RC0RG_0RD1RA_1LE0RF_0LA0LE_1LB---_0RA0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20589562). vm_cast_no_check (eq_refl (Some true)). Qed.
