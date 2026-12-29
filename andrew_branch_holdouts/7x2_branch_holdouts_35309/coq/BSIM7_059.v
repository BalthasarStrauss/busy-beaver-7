(* BSIM7_059.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 59) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30065625147 ops=326003 p=12 *)
Lemma bsim_059_00 : halts (TM_from_str "1RB1RG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1RF0RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11374311909 ops=327100 p=12 *)
Lemma bsim_059_01 : halts (TM_from_str "1RB1RD_1RC0RA_1LA0LB_0LD1LE_1RF0LE_0RG---_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 327116). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11374311907 ops=327100 p=12 *)
Lemma bsim_059_02 : halts (TM_from_str "1RB1RD_1RC0RA_1LA0LB_0LF1LE_1RF0LE_0RG---_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 327116). vm_cast_no_check (eq_refl (Some true)). Qed.
