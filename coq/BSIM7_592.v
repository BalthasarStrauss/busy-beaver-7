(* BSIM7_592.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 592) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=288543803912 ops=55608037 p=12 *)
Lemma bsim_592_00 : halts (TM_from_str "1RB1RE_1LC1LF_1RA1LD_0LB---_0RA1RF_1RE0RG_1LD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55608053). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=191812092521 ops=56021636 p=12 *)
Lemma bsim_592_01 : halts (TM_from_str "1RB1RC_0LC1LE_1RA1LD_1LB---_0LG1RF_1LG0RE_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56021652). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=88159982269 ops=56176379 p=12 *)
Lemma bsim_592_02 : halts (TM_from_str "1RB0RB_1RC1RB_1LD1RG_1RG0LE_0LF0LF_1LC1LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56176395). vm_cast_no_check (eq_refl (Some true)). Qed.
