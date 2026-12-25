(* BSIM7_736.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22928506102694 ops=27133232 p=12 *)
Lemma bsim_736_00 : halts (TM_from_str "1RB0LG_1LC1LF_1RD1LB_1LE0RE_1RA1LC_0LA0LB_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27133248). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29589359108 ops=27243951 p=8 *)
Lemma bsim_736_01 : halts (TM_from_str "1RB1RE_1RC0RD_1LD1RE_1LE0LD_0RA1RF_0RB0RG_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27243967). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=117411470028010 ops=27933853 p=12 *)
Lemma bsim_736_02 : halts (TM_from_str "1RB0LF_1RC1LC_1LD0RC_1LE1LD_0LA0LB_0LG1RC_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27933869). vm_cast_no_check (eq_refl (Some true)). Qed.
