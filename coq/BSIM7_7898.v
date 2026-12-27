(* BSIM7_7898.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107752369512918 ops=33550424 p=10 *)
Lemma bsim_7898_00 : halts (TM_from_str "1RB1LD_1RC1RA_1LD0RB_1RB0LE_1LF1RB_---0LG_1LF0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33550440). vm_cast_no_check (eq_refl (Some true)). Qed.
