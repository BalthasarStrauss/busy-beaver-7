(* BSIM7_449.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 449) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75903513438 ops=821008 p=12 *)
Lemma bsim_449_00 : halts (TM_from_str "1RB1LE_1RC0RG_0RD1RA_1LD0LE_1RF0LE_0RC1RC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 821024). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26892943045 ops=824819 p=12 *)
Lemma bsim_449_01 : halts (TM_from_str "1RB1RE_1LC0RC_1RE0LD_1LB1LF_0RE0RA_0LG---_0LE1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 824835). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14016510087 ops=833913 p=12 *)
Lemma bsim_449_02 : halts (TM_from_str "1RB---_1LC0LE_0LF0LD_1RE0RD_1LB0RD_1RA0LG_1LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 833929). vm_cast_no_check (eq_refl (Some true)). Qed.
