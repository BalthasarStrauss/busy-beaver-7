(* BSIM7_541.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139813207118 ops=1084172 p=12 *)
Lemma bsim_541_00 : halts (TM_from_str "1RB1LG_1LC---_0LA1RD_1LE0RD_0LF0LB_0RG1LC_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084188). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46595257535 ops=1085922 p=12 *)
Lemma bsim_541_01 : halts (TM_from_str "1RB1LB_1LC1RE_1LF0LD_1LA---_0RB0RE_0LG0RG_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1085938). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46594802483 ops=1085922 p=12 *)
Lemma bsim_541_02 : halts (TM_from_str "1RB1LB_1LC1RE_1LF0LD_1LA---_0RB0RE_0LG1LF_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1085938). vm_cast_no_check (eq_refl (Some true)). Qed.
