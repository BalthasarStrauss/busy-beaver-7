(* BSIM7_542.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 542) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62126251617 ops=1085922 p=12 *)
Lemma bsim_542_00 : halts (TM_from_str "1RB1LB_1LC1RE_1RF0LD_1LA---_0RB0RE_0LG1LF_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1085938). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15200371027 ops=1094436 p=12 *)
Lemma bsim_542_01 : halts (TM_from_str "1RB1RG_0LC1RC_1RA0RD_1LE0RB_0LF---_1RF1LB_0LE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1094452). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15200371027 ops=1094436 p=12 *)
Lemma bsim_542_02 : halts (TM_from_str "1RB1RG_0LC1RC_1RA0RD_1LE0RB_0LF---_1RF1LB_1LE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1094452). vm_cast_no_check (eq_refl (Some true)). Qed.
