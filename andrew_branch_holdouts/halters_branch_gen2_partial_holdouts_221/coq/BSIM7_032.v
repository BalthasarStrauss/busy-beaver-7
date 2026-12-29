(* BSIM7_032.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 32) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=901835794 ops=213249 p=12 *)
Lemma bsim_032_00 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE0RG_1LF1LE_1RA0LE_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 213265). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=901833447 ops=213255 p=12 *)
Lemma bsim_032_01 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE1LG_1LF1LE_1RA0LE_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 213271). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=903814194 ops=213553 p=12 *)
Lemma bsim_032_02 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE0RG_1LF1LE_1RA0LE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 213569). vm_cast_no_check (eq_refl (Some true)). Qed.
