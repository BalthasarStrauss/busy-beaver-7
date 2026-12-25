(* BSIM7_817.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082556668822 ops=33681819 p=12 *)
Lemma bsim_817_00 : halts (TM_from_str "1RB0RC_1RC0RF_0RD0LD_1LE1RB_1LA0LE_1RF1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33681835). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=90479579187532 ops=33789205 p=10 *)
Lemma bsim_817_01 : halts (TM_from_str "1RB0RA_1RC1LC_1LD1RA_0LF1LE_0RB1LC_1LG0LC_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33789221). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19153984715980 ops=33886491 p=12 *)
Lemma bsim_817_02 : halts (TM_from_str "1RB1RE_1LC1RA_1LD1LC_1LE1LF_1RA0RA_0LC1LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33886507). vm_cast_no_check (eq_refl (Some true)). Qed.
