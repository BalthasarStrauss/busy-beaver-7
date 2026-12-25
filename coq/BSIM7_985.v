(* BSIM7_985.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 985) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18325393030104 ops=32039173 p=12 *)
Lemma bsim_985_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_0RB0LF_1RF1RD_0LG0RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32039189). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61393832394648 ops=32315334 p=10 *)
Lemma bsim_985_01 : halts (TM_from_str "1RB---_0RC1RF_1LD1RG_0LE0LD_1RA1LD_1RB0RC_1RE1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32315350). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44042781004617 ops=32436022 p=12 *)
Lemma bsim_985_02 : halts (TM_from_str "1RB0LB_1LC0RF_0LC1LD_0LE0RA_1LF1RF_1RA1LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32436038). vm_cast_no_check (eq_refl (Some true)). Qed.
