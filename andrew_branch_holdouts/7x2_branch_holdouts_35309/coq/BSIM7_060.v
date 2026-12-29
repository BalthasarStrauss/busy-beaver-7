(* BSIM7_060.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 60) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11374311909 ops=327100 p=12 *)
Lemma bsim_060_00 : halts (TM_from_str "1RB1RD_1RC0RA_1LA0LB_1LD1LE_1RF0LE_0RG---_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 327116). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11374311907 ops=327100 p=12 *)
Lemma bsim_060_01 : halts (TM_from_str "1RB1RD_1RC0RA_1LA0LB_1LF1LE_1RF0LE_0RG---_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 327116). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11374311912 ops=327101 p=12 *)
Lemma bsim_060_02 : halts (TM_from_str "1RB1RD_1RC0RA_1LA0LB_0RD1LE_1RF0LE_0RG---_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 327117). vm_cast_no_check (eq_refl (Some true)). Qed.
