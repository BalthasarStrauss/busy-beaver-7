(* BSIM7_036.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 36) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2763355095312 ops=38252765 p=12 *)
Lemma bsim_036_00 : halts (TM_from_str "1RB0RC_0LC0RC_0RA0RD_1LE1RA_1LF0LF_0LC0LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38252781). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=230557222165247 ops=38392838 p=12 *)
Lemma bsim_036_01 : halts (TM_from_str "1RB1RG_1LC1RD_1LC1LA_0RA1LE_0RF1RE_0RB0LB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38392854). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17514315822 ops=38406679 p=6 *)
Lemma bsim_036_02 : halts (TM_from_str "1RB1RD_0RC1LD_1LA0RE_1RG0LE_0LF0LB_1RD---_1RA0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38406695). vm_cast_no_check (eq_refl (Some true)). Qed.
