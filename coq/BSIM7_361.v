(* BSIM7_361.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 361) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145068608841 ops=46546609 p=12 *)
Lemma bsim_361_00 : halts (TM_from_str "1RB0RC_1RC1LB_0RD1RE_1LD0LB_1RE1RF_1RG0LA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46546625). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=202229648114141 ops=59152224 p=10 *)
Lemma bsim_361_01 : halts (TM_from_str "1RB1RF_1LC1LB_0LD0RB_1LE1LG_1LF1LB_1RA0RF_---0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 59152240). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=240749661692601 ops=59716415 p=10 *)
Lemma bsim_361_02 : halts (TM_from_str "1RB1RG_1RC1RE_1LD0LC_1LE1LC_1RF1RE_1LA0LB_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 59716431). vm_cast_no_check (eq_refl (Some true)). Qed.
