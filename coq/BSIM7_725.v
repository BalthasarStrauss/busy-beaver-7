(* BSIM7_725.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19546882703654 ops=22019344 p=12 *)
Lemma bsim_725_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RB_0LG1LE_0LF---_1LA1LF_1LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22019360). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4468475292785 ops=22056722 p=12 *)
Lemma bsim_725_01 : halts (TM_from_str "1RB0LD_1LC0RD_0RE1LD_0LC0LD_1RE0RF_0RG1RA_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22056738). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=96757132305936 ops=22282465 p=12 *)
Lemma bsim_725_02 : halts (TM_from_str "1RB1LE_1RC1RC_1LD0RF_0LG1LA_0LB0LD_0RC1LB_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22282481). vm_cast_no_check (eq_refl (Some true)). Qed.
