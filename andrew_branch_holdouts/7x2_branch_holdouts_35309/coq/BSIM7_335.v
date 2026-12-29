(* BSIM7_335.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 335) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45829918854 ops=662360 p=10 *)
Lemma bsim_335_00 : halts (TM_from_str "1RB0RA_1RC1LE_1LD0RA_---1LB_0LF0RE_1LG0LE_0LB0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 662376). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17678929414 ops=668691 p=12 *)
Lemma bsim_335_01 : halts (TM_from_str "1RB0RG_1LC1RE_1LF0LD_1LA---_0RB0RE_0LG0RG_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668707). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17678649124 ops=668691 p=12 *)
Lemma bsim_335_02 : halts (TM_from_str "1RB0RG_1LC1RE_1LF0LD_1LA---_0RB0RE_0LG1LF_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668707). vm_cast_no_check (eq_refl (Some true)). Qed.
