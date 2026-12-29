(* BSIM7_1496.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1496) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=413452441816 ops=2763079 p=12 *)
Lemma bsim_1496_00 : halts (TM_from_str "1RB0LB_1RC---_0RD0RC_1LE1LB_0LF0LA_1LG0RD_0RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2763095). vm_cast_no_check (eq_refl (Some true)). Qed.
