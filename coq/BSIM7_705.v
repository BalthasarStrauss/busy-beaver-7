(* BSIM7_705.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516772 ops=34342108 p=7 *)
Lemma bsim_705_00 : halts (TM_from_str "1RB0LA_1LC0RF_1RB1LD_0LE1RA_0RC0RG_0RD1RG_1RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=100935533478551 ops=34372552 p=12 *)
Lemma bsim_705_01 : halts (TM_from_str "1RB1RF_1RC0LB_0RD0RC_1LE1RF_1LD---_0RG1LB_1RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34372568). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61200034572520 ops=34624166 p=12 *)
Lemma bsim_705_02 : halts (TM_from_str "1RB0LG_1LC0RF_0LD0LC_1RE0LA_0RA---_0RC1LF_1LG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34624182). vm_cast_no_check (eq_refl (Some true)). Qed.
