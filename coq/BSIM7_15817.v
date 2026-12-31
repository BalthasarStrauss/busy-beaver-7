(* BSIM7_15817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28072882506059 ops=27435151 p=12 *)
Lemma bsim_15817_00 : halts (TM_from_str "1RB1LG_1RC---_1RD0RB_0RE1RD_1LF1RC_0LA0LF_0LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27435167). vm_cast_no_check (eq_refl (Some true)). Qed.
