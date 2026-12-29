(* BSIM7_226.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 226) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11719993701 ops=490649 p=8 *)
Lemma bsim_226_00 : halts (TM_from_str "1RB1RA_1LC0RG_0RC1LD_0RA1LE_1LF0LE_0LC---_1LD0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490665). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11719993699 ops=490649 p=8 *)
Lemma bsim_226_01 : halts (TM_from_str "1RB1RA_1LC0RG_0RC1LD_0RA1LE_1LF0LE_0LC---_1RA0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490665). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11719993703 ops=490649 p=8 *)
Lemma bsim_226_02 : halts (TM_from_str "1RB1RA_1LC0RG_0RC1LD_0RA1LE_1LF0LE_0LC---_1RF0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490665). vm_cast_no_check (eq_refl (Some true)). Qed.
