(* BSIM7_728.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=333779317818 ops=23280669 p=10 *)
Lemma bsim_728_00 : halts (TM_from_str "1RB0RE_0LC1RA_0LF1LD_1LE0LA_0RB0LG_0RA---_1LA0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23280685). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=102370725499 ops=23620306 p=12 *)
Lemma bsim_728_01 : halts (TM_from_str "1RB0RC_1LC1RC_0RG1LD_1LE0LF_1LA0LB_---1RA_1RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23620322). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31292500503799 ops=23788128 p=12 *)
Lemma bsim_728_02 : halts (TM_from_str "1RB1LD_1LB0RC_1RA1RD_0RE0LF_1LF1RG_1RA1LC_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23788144). vm_cast_no_check (eq_refl (Some true)). Qed.
