(* BSIM7_537.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108743795146 ops=1084170 p=12 *)
Lemma bsim_537_00 : halts (TM_from_str "1RB1LG_0RC---_1LD0RC_0LE0LB_0RG1LF_0LA1RC_1RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084186). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=139812865774 ops=1084170 p=12 *)
Lemma bsim_537_01 : halts (TM_from_str "1RB1LG_0RC---_1LD0RC_0LE0LB_0RG1LF_0LA1RC_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084186). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108744136452 ops=1084170 p=12 *)
Lemma bsim_537_02 : halts (TM_from_str "1RB1LG_1LC---_0LA1RD_1LE0RD_0LF1LB_0RG1LC_1RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084186). vm_cast_no_check (eq_refl (Some true)). Qed.
