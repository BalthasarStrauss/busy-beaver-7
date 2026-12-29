(* BSIM7_4389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19737307108 ops=50237328 p=4 *)
Lemma bsim_4389_00 : halts (TM_from_str "1RB0RF_0LC0LF_1RD1LB_0RE0RD_0RF0RC_1LG---_0LA0RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 50237344). vm_cast_no_check (eq_refl (Some true)). Qed.
