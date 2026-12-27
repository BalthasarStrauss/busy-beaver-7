(* BSIM7_4358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37401723681 ops=32437385 p=12 *)
Lemma bsim_4358_00 : halts (TM_from_str "1RB1RD_0LC0LD_---1RD_1RE1LD_1LA0RF_1LG1RF_0LG1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32437401). vm_cast_no_check (eq_refl (Some true)). Qed.
