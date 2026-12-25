(* BSIM7_601.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 601) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171823497010 ops=58309696 p=12 *)
Lemma bsim_601_00 : halts (TM_from_str "1RB---_0LC0RC_0LD1RC_1LF1RE_1LF0RD_1LG1LE_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58309712). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=171823485258 ops=58309696 p=12 *)
Lemma bsim_601_01 : halts (TM_from_str "1RB0RG_1LC1RD_1LE1LD_1LC0RB_1LF0LC_1RA---_1LC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58309712). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=171823485260 ops=58309734 p=12 *)
Lemma bsim_601_02 : halts (TM_from_str "1RB1LA_0LA1RC_1RD0LG_1RE1RC_0RF0RD_1LB---_1RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58309750). vm_cast_no_check (eq_refl (Some true)). Qed.
