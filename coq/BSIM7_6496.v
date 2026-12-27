(* BSIM7_6496.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6496) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25623252081734 ops=21674325 p=12 *)
Lemma bsim_6496_00 : halts (TM_from_str "1RB0LA_0LC1RC_1RD1LA_0RE0RG_0RF1RF_1LB0LB_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21674341). vm_cast_no_check (eq_refl (Some true)). Qed.
