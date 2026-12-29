(* BSIM7_292.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 292) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51541050356 ops=559249 p=12 *)
Lemma bsim_292_00 : halts (TM_from_str "1RB1RF_0RC0RB_0RD---_1LD0LE_1RA1LE_1LF1RG_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 559265). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51541050356 ops=559249 p=12 *)
Lemma bsim_292_01 : halts (TM_from_str "1RB1RF_0RC0RB_0RD---_1LD0LE_1RA1LE_1LF1RG_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 559265). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51541050356 ops=559249 p=12 *)
Lemma bsim_292_02 : halts (TM_from_str "1RB1RF_0RC0RB_0RD---_1LD0LE_1RA1LE_1LF1RG_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 559265). vm_cast_no_check (eq_refl (Some true)). Qed.
