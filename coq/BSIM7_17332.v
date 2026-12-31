(* BSIM7_17332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49086878507694 ops=21760494 p=12 *)
Lemma bsim_17332_00 : halts (TM_from_str "1RB0RG_1LC0RF_0RE1LD_0LC1LB_1RB---_0RC1RA_1RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21760510). vm_cast_no_check (eq_refl (Some true)). Qed.
