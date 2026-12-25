(* BSIM7_376.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84915692061 ops=25383078 p=12 *)
Lemma bsim_376_00 : halts (TM_from_str "1RB1RD_1LC0LA_0RA1LB_0RE1RA_1RF0LC_1LG1LB_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25383094). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=113188060299 ops=30399635 p=12 *)
Lemma bsim_376_01 : halts (TM_from_str "1RB1LB_0LC0RD_1LA1RC_1RE1RB_1LF0RC_0LG0LE_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30399651). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65637481772 ops=31304675 p=12 *)
Lemma bsim_376_02 : halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_0RE1RC_0LF1RG_1LG---_1RE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304691). vm_cast_no_check (eq_refl (Some true)). Qed.
