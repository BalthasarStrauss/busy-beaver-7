(* BSIM7_6356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18652558058 ops=36397388 p=12 *)
Lemma bsim_6356_00 : halts (TM_from_str "1RB1LF_1RC0LF_1LD0RB_0RC1LE_0LG0LD_1RB1LB_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36397404). vm_cast_no_check (eq_refl (Some true)). Qed.
