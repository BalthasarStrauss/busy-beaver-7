(* BSIM7_1193.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1193) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113771885094007 ops=20779454 p=12 *)
Lemma bsim_1193_00 : halts (TM_from_str "1RB0RG_1LC0RB_1RA1LD_1LE0LD_0LF0LB_1RC---_1RC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20779470). vm_cast_no_check (eq_refl (Some true)). Qed.
