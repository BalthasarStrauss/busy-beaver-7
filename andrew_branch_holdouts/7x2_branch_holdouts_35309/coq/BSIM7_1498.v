(* BSIM7_1498.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=413451561364 ops=2763079 p=12 *)
Lemma bsim_1498_00 : halts (TM_from_str "1RB0LB_1RC---_0RD0RC_1LE1LG_0LF0LA_1LG0RD_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2763095). vm_cast_no_check (eq_refl (Some true)). Qed.
