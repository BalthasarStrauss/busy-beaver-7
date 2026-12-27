(* BSIM7_9598.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11728128224326 ops=23067108 p=12 *)
Lemma bsim_9598_00 : halts (TM_from_str "1RB1RF_1LC1LA_0RA0LD_1LE0LG_0LB0LA_0RA0RF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23067124). vm_cast_no_check (eq_refl (Some true)). Qed.
