(* BSIM7_4386.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19737307086 ops=50237326 p=4 *)
Lemma bsim_4386_00 : halts (TM_from_str "1RB0RF_0LC0LF_1RD1LB_0RE0RD_0RF0RC_1LG---_0LA1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 50237342). vm_cast_no_check (eq_refl (Some true)). Qed.
