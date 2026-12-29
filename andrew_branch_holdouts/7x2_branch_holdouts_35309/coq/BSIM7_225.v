(* BSIM7_225.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 225) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11719763517 ops=490647 p=8 *)
Lemma bsim_225_00 : halts (TM_from_str "1RB1RA_1LC0RG_0RE1LD_0LC1LF_0RA---_1LD0LF_0RC0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490663). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11719763517 ops=490647 p=8 *)
Lemma bsim_225_01 : halts (TM_from_str "1RB1RA_1LC0RG_0RE1LD_0LC1LF_0RA---_1LD0LF_1RC0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490663). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11719993703 ops=490649 p=8 *)
Lemma bsim_225_02 : halts (TM_from_str "1RB1RA_1LC0RG_0RC1LD_0RA1LE_1LF0LE_0LC---_1LC0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490665). vm_cast_no_check (eq_refl (Some true)). Qed.
