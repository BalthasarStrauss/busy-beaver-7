(* BSIM7_16050.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16050) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42705665507581 ops=21085942 p=12 *)
Lemma bsim_16050_00 : halts (TM_from_str "1RB1LB_1LC0RF_0LG1LD_0LE---_1LA1LB_1RB0RF_1LE1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21085958). vm_cast_no_check (eq_refl (Some true)). Qed.
