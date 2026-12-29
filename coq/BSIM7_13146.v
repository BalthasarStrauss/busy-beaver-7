(* BSIM7_13146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61120842748415 ops=23740451 p=12 *)
Lemma bsim_13146_00 : halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_---0LE_0RB0LF_1LG0RB_1LC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23740467). vm_cast_no_check (eq_refl (Some true)). Qed.
