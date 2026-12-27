(* BSIM7_5904.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5904) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=329052740388130 ops=37040565 p=10 *)
Lemma bsim_5904_00 : halts (TM_from_str "1RB0LD_1RC1LE_1LA0RD_0RG0RC_1LB1LF_0LE---_0LB1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37040581). vm_cast_no_check (eq_refl (Some true)). Qed.
