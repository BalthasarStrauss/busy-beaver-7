(* BSIM7_11246.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11246) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=223119737575792 ops=46708236 p=12 *)
Lemma bsim_11246_00 : halts (TM_from_str "1RB0LF_1LC0RB_0LE1LD_1LA1LB_0RA1LF_1LA0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46708252). vm_cast_no_check (eq_refl (Some true)). Qed.
