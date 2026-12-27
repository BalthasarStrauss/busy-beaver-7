(* BSIM7_8195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737731645417 ops=38338844 p=12 *)
Lemma bsim_8195_00 : halts (TM_from_str "1RB1LB_1RC1LB_1LD0RB_0LA1LE_1LD0LF_1LB0LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38338860). vm_cast_no_check (eq_refl (Some true)). Qed.
