(* BSIM7_12108.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12108) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59158721471 ops=23572183 p=10 *)
Lemma bsim_12108_00 : halts (TM_from_str "1RB1LG_0RC---_1RD0LA_1RE1RC_1LF0RD_0LB1LE_1LD0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23572199). vm_cast_no_check (eq_refl (Some true)). Qed.
