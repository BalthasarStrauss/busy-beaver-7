(* BSIM7_879.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65772194170646 ops=27912217 p=12 *)
Lemma bsim_879_00 : halts (TM_from_str "1RB---_0RC0RB_1LD1LG_1LE0LD_0LF1LC_1LG0LA_1RB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27912233). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=117411502848794 ops=27933853 p=12 *)
Lemma bsim_879_01 : halts (TM_from_str "1RB0LF_1RC1LC_1LD0RC_1LE0RB_0LA0LB_0LG1RC_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27933869). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42125727625598 ops=27988776 p=12 *)
Lemma bsim_879_02 : halts (TM_from_str "1RB1RG_1LC1LB_0RD0LB_1RF0LE_1RE0RC_1RA0LB_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27988792). vm_cast_no_check (eq_refl (Some true)). Qed.
