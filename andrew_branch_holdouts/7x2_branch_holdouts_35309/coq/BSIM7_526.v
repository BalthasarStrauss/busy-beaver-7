(* BSIM7_526.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 526) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12714369272 ops=1044939 p=12 *)
Lemma bsim_526_00 : halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB1LG_0RB1RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1044955). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19625382229 ops=1046848 p=7 *)
Lemma bsim_526_01 : halts (TM_from_str "1RB1RG_1RC0LB_0RD1RE_0LE0RB_1LF0RA_---0LA_0LF1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 1046864). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12160892495 ops=1054914 p=6 *)
Lemma bsim_526_02 : halts (TM_from_str "1RB0LD_0RC---_1LC1RD_0RE1LE_1LF0LA_1LD0LG_0RA1LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1054930). vm_cast_no_check (eq_refl (Some true)). Qed.
