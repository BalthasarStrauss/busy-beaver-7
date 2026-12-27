(* BSIM7_2287.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2287) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2694005158076 ops=31928779 p=7 *)
Lemma bsim_2287_00 : halts (TM_from_str "1RB1LD_1RC1RC_0LA0RC_1LF0LE_1LB1LA_1LC0LG_---0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31928795). vm_cast_no_check (eq_refl (Some true)). Qed.
