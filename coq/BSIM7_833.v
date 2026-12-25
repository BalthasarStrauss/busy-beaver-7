(* BSIM7_833.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95449174199523 ops=43262837 p=12 *)
Lemma bsim_833_00 : halts (TM_from_str "1RB1RF_1RC1RG_0RD0LC_1LE1RD_1LC0RA_1LB0RD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43262853). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203143836253755 ops=43800646 p=12 *)
Lemma bsim_833_01 : halts (TM_from_str "1RB1RD_1RC0RC_1LA0RB_1LF1LE_0RA0LD_1RC0LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43800662). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=135429296784271 ops=43800646 p=12 *)
Lemma bsim_833_02 : halts (TM_from_str "1RB1RD_1RC0RC_1LA0RB_1LF1LE_0RA0RF_1RC1LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43800662). vm_cast_no_check (eq_refl (Some true)). Qed.
