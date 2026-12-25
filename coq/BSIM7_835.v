(* BSIM7_835.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 835) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965049572089 ops=43890277 p=12 *)
Lemma bsim_835_00 : halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RE0LF_1RB0RA_0LG---_1RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43890293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=130388917597014 ops=43896955 p=12 *)
Lemma bsim_835_01 : halts (TM_from_str "1RB0RA_0LC0RA_1LF0RD_1LE---_0LC0LF_1RA0LG_1RB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43896971). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92649761543580 ops=44016505 p=12 *)
Lemma bsim_835_02 : halts (TM_from_str "1RB1RE_0RC1RA_1LC1LD_1RB0LD_1RF0RB_0RG---_1RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44016521). vm_cast_no_check (eq_refl (Some true)). Qed.
