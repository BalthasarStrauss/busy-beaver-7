(* BSIM7_036.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 36) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=903789472 ops=213891 p=12 *)
Lemma bsim_036_00 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE1RG_1LF1LE_1RA0LE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 213907). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=903789478 ops=213891 p=12 *)
Lemma bsim_036_01 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE1RG_1LF1LE_1RA0LE_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 213907). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=903789478 ops=213891 p=12 *)
Lemma bsim_036_02 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE1RG_1LF1LE_1RA0LE_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 213907). vm_cast_no_check (eq_refl (Some true)). Qed.
