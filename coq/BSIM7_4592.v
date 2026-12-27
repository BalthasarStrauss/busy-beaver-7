(* BSIM7_4592.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4592) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30624843682 ops=30054261 p=12 *)
Lemma bsim_4592_00 : halts (TM_from_str "1RB---_0LC1RF_0LD1LD_0LE1RG_1RA1LC_0RB0RA_0LG1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30054277). vm_cast_no_check (eq_refl (Some true)). Qed.
