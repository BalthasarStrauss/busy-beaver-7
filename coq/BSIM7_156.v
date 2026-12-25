(* BSIM7_156.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760931443595 ops=20306528 p=12 *)
Lemma bsim_156_00 : halts (TM_from_str "1RB1RA_0RC1RD_0LD1RC_1LE0RG_1RF0LE_0LF1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=37488057361947 ops=23447447 p=12 *)
Lemma bsim_156_01 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RB_1LA0LF_0RF---_1LG1LF_0LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23447463). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17792967898382 ops=23986097 p=12 *)
Lemma bsim_156_02 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1LE1LB_0LF1LG_1LA0LC_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23986113). vm_cast_no_check (eq_refl (Some true)). Qed.
