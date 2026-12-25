(* BSIM7_225.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 225) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36136684934 ops=26164533 p=12 *)
Lemma bsim_225_00 : halts (TM_from_str "1RB0LE_1LC1RA_0LE1LD_1LE1LC_1RF1LA_0RG1LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164549). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49063843343002 ops=26187037 p=12 *)
Lemma bsim_225_01 : halts (TM_from_str "1RB0LA_1LC1RD_1RG1LD_1RE0LA_---0RF_0RC1RF_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26187053). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=752890641623355 ops=36677254 p=12 *)
Lemma bsim_225_02 : halts (TM_from_str "1RB1LD_1LC0RF_0RD1LB_1LF1RE_0RA1RC_1RG0LD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36677270). vm_cast_no_check (eq_refl (Some true)). Qed.
