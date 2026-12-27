(* BSIM7_9061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121898449755014 ops=20779454 p=12 *)
Lemma bsim_9061_00 : halts (TM_from_str "1RB0RF_1LC0RB_1RA1LD_1LE0LD_0LF0LB_1RC0LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20779470). vm_cast_no_check (eq_refl (Some true)). Qed.
