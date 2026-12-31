(* BSIM7_16539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72497409007 ops=22234326 p=12 *)
Lemma bsim_16539_00 : halts (TM_from_str "1RB0RG_0RC0LF_0LD---_1LE1RB_0RF1LD_0RA1RF_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22234342). vm_cast_no_check (eq_refl (Some true)). Qed.
