(* BSIM7_5257.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131723994908 ops=28667887 p=12 *)
Lemma bsim_5257_00 : halts (TM_from_str "1RB0LE_1LC1LA_0RD1LB_---1RC_1RF1LG_0RA0RE_0LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28667903). vm_cast_no_check (eq_refl (Some true)). Qed.
