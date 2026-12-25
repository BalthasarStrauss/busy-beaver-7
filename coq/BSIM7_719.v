(* BSIM7_719.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33382966096 ops=20301728 p=12 *)
Lemma bsim_719_00 : halts (TM_from_str "1RB0RF_0LC1RG_1LF1LD_1LE1LB_1RC0LC_1RD1RE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20301744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=112275843064403 ops=20306528 p=12 *)
Lemma bsim_719_01 : halts (TM_from_str "1RB1RA_1RC0LA_0RD1RE_0LE1RD_1LF0RG_1RA0LF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20596927065965 ops=20368346 p=12 *)
Lemma bsim_719_02 : halts (TM_from_str "1RB---_0RC1RD_0RD1RF_1LE1RB_0LF0LE_0RA0LG_1LE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20368362). vm_cast_no_check (eq_refl (Some true)). Qed.
