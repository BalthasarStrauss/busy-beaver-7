(* BSIM7_610.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 610) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101934105121 ops=62068013 p=12 *)
Lemma bsim_610_00 : halts (TM_from_str "1RB0RF_1RC1LB_1LD0RG_1RF1LE_---1LF_1LC0LB_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62068029). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101934105093 ops=62068013 p=12 *)
Lemma bsim_610_01 : halts (TM_from_str "1RB0RF_1RC1LB_1LD0RG_1RG1LE_---1LF_1LC0LB_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62068029). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=182597298759 ops=62120246 p=12 *)
Lemma bsim_610_02 : halts (TM_from_str "1RB0RC_1LA1RD_1RG1LB_1RA1LE_1RF0LD_0LG1RE_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62120262). vm_cast_no_check (eq_refl (Some true)). Qed.
