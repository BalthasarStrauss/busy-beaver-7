(* BSIM7_15688.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15688) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153593331845433 ops=27111155 p=12 *)
Lemma bsim_15688_00 : halts (TM_from_str "1RB0LF_1RC1LG_1LD0RB_0LE0LD_0RF1LA_1LB---_0RC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27111171). vm_cast_no_check (eq_refl (Some true)). Qed.
