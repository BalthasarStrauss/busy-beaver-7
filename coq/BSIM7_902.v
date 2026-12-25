(* BSIM7_902.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84828348011 ops=40359921 p=12 *)
Lemma bsim_902_00 : halts (TM_from_str "1RB0LC_0LC0RG_1RF1LD_1RE1LC_---1LA_0RA0RB_1LD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40359937). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=140737826709693 ops=40370422 p=12 *)
Lemma bsim_902_01 : halts (TM_from_str "1RB1RB_0RC0RE_0LD0LG_1LE---_0RF1LF_1LC0RA_1RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40370438). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=162966235403469 ops=40974290 p=8 *)
Lemma bsim_902_02 : halts (TM_from_str "1RB1LD_1RC0RE_1LA1RF_1LA0LD_1RD0RA_1RG0RB_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40974306). vm_cast_no_check (eq_refl (Some true)). Qed.
