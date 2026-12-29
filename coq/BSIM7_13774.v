(* BSIM7_13774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20226998057311 ops=21736757 p=12 *)
Lemma bsim_13774_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RB_0RE0LD_0LB0LF_1LG---_0LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21736773). vm_cast_no_check (eq_refl (Some true)). Qed.
