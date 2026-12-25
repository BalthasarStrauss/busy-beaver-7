(* BSIM7_105.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=295918760502 ops=86333355 p=12 *)
Lemma bsim_105_00 : halts (TM_from_str "1RB0LE_0RC1RD_1LA0LA_1LA0RG_---0LF_1RD1LF_1LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86333371). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=295959075316 ops=86333355 p=12 *)
Lemma bsim_105_01 : halts (TM_from_str "1RB0LG_1LB0RC_0LD1LA_1RE1RC_1RF1LE_1LD0RB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86333371). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=148221185328 ops=86370939 p=12 *)
Lemma bsim_105_02 : halts (TM_from_str "1RB0RB_1LC1RB_0LE0LD_1RA1RD_0LF0RC_0RG1LF_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86370955). vm_cast_no_check (eq_refl (Some true)). Qed.
