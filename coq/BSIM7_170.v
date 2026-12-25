(* BSIM7_170.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=258968250446051 ops=44468463 p=12 *)
Lemma bsim_170_00 : halts (TM_from_str "1RB0LF_0LC1RE_1LG0LD_1LA1LB_1LF---_0RC0RF_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44468479). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=427221400678 ops=48743248 p=12 *)
Lemma bsim_170_01 : halts (TM_from_str "1RB0RA_1LC0RG_1RG1LD_0LE---_0LF1LC_0LG1RF_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=138810015135 ops=56293644 p=12 *)
Lemma bsim_170_02 : halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LA1RE_0RF1RG_0RD1LC_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56293660). vm_cast_no_check (eq_refl (Some true)). Qed.
