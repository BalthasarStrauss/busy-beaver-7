(* BSIM7_8466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152417792744449 ops=39993816 p=12 *)
Lemma bsim_8466_00 : halts (TM_from_str "1RB0LA_1RC1LD_1RD0RC_1LE1LG_0LF0RB_1LB0LA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39993832). vm_cast_no_check (eq_refl (Some true)). Qed.
