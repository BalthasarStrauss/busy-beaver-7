(* BSIM7_6641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169008666260980 ops=38205628 p=6 *)
Lemma bsim_6641_00 : halts (TM_from_str "1RB1RC_1LC0RB_1RE1LD_1RB1LG_1LF0RC_0LA0LF_---1LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38205644). vm_cast_no_check (eq_refl (Some true)). Qed.
