(* BSIM7_001.v — 5 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10737943279 ops=148553 p=12 *)
Lemma bsim_001_00 : halts (TM_from_str "1RB0RE_1RC0RE_1LD0LG_1LA0LD_1RF0LB_0RA0RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 148569). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10737943301 ops=148553 p=12 *)
Lemma bsim_001_01 : halts (TM_from_str "1RB0RE_1RC0RE_1LD0RC_1LA0LD_1RF0LB_0RA0RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 148569). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10737943288 ops=148553 p=12 *)
Lemma bsim_001_02 : halts (TM_from_str "1RB0RE_1RC0RE_1LD1LC_1LA0LD_1RF0LB_0RA0RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 148569). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10737943280 ops=148553 p=12 *)
Lemma bsim_001_03 : halts (TM_from_str "1RB0RE_1RC0RE_1LD1LF_1LA0LD_1RF0LB_0RA0RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 148569). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10737943279 ops=148553 p=12 *)
Lemma bsim_001_04 : halts (TM_from_str "1RB0RE_1RC0RE_1LD1LG_1LA0LD_1RF0LB_0RA0RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 148569). vm_cast_no_check (eq_refl (Some true)). Qed.
