(* BSIM7_243.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173353547883243 ops=23356986 p=11 *)
Lemma bsim_243_00 : halts (TM_from_str "1RB0LF_1RC---_0RD1LF_1LD0RE_0LA1RA_0RG1RF_1LE1LC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 23357002). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19563131481426 ops=23417355 p=12 *)
Lemma bsim_243_01 : halts (TM_from_str "1RB1LG_1RC1RE_0RD0RE_1LB0RA_1LF1RB_0LA0LF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23417371). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39414250859470 ops=24134336 p=12 *)
Lemma bsim_243_02 : halts (TM_from_str "1RB0LG_0RC1LB_1LD0LE_1RE0RD_1LF0RD_1RE1LA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134352). vm_cast_no_check (eq_refl (Some true)). Qed.
