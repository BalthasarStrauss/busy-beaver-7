(* BSIM7_042.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 42) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48081634375668 ops=42662949 p=12 *)
Lemma bsim_042_00 : halts (TM_from_str "1RB1RC_1LA0RG_1LB0LD_0RE0LE_1LF1LE_0LC---_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42662965). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50672998399 ops=42945551 p=12 *)
Lemma bsim_042_01 : halts (TM_from_str "1RB0RA_1RC1RE_1LD0RA_1LE1LB_1RB0LF_1LG1LD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42945567). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101571940662501 ops=43800646 p=12 *)
Lemma bsim_042_02 : halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LC0RA_1RB1RF_0RB0RF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43800662). vm_cast_no_check (eq_refl (Some true)). Qed.
