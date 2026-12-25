(* BSIM7_507.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 507) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57941166834 ops=22712161 p=12 *)
Lemma bsim_507_00 : halts (TM_from_str "1RB0RE_1RC1RA_1RD1RG_1LE0RC_0LF1LE_1LC1LA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22712177). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=99239182875 ops=22728763 p=12 *)
Lemma bsim_507_01 : halts (TM_from_str "1RB1LE_1LC1RB_---1LD_1RA1LF_0LC0LF_1LA0RG_0LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22728779). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42668952959 ops=23030063 p=12 *)
Lemma bsim_507_02 : halts (TM_from_str "1RB0RG_1LC0RA_1RD1LC_0LG1RE_0RC0LF_1RA1LE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23030079). vm_cast_no_check (eq_refl (Some true)). Qed.
