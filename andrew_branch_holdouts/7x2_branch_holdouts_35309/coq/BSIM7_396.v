(* BSIM7_396.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20581385844 ops=722902 p=12 *)
Lemma bsim_396_00 : halts (TM_from_str "1RB0LG_1RC1RF_1LD0RE_1RA1LC_0RB0LF_0LC1LA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 722918). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20581385843 ops=722902 p=12 *)
Lemma bsim_396_01 : halts (TM_from_str "1RB0LG_1RC1RF_1LD0RE_1RA1LC_0RB0LF_0LC1RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 722918). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27025548338 ops=725389 p=12 *)
Lemma bsim_396_02 : halts (TM_from_str "1RB0LD_1RC1LF_0RD0RC_1RE0RG_0LB1LE_1LE0LA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725405). vm_cast_no_check (eq_refl (Some true)). Qed.
