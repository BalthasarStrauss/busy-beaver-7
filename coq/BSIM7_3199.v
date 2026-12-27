(* BSIM7_3199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34223531967539 ops=24081718 p=12 *)
Lemma bsim_3199_00 : halts (TM_from_str "1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LB0RB_1LG---_1LB0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24081734). vm_cast_no_check (eq_refl (Some true)). Qed.
