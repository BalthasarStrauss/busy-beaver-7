(* BSIM7_17649.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17649) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173353477453631 ops=22859248 p=9 *)
Lemma bsim_17649_00 : halts (TM_from_str "1RB1LG_0LC0LA_1RD0LD_0RE1LE_1LF0RG_1LA---_0LC1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22859264). vm_cast_no_check (eq_refl (Some true)). Qed.
