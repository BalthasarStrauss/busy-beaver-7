(* BSIM7_6296.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6296) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891245347914 ops=25633738 p=12 *)
Lemma bsim_6296_00 : halts (TM_from_str "1RB1LG_0LC1RC_1RE0LD_1LA1LB_1RF---_1LF0RG_0RB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633754). vm_cast_no_check (eq_refl (Some true)). Qed.
