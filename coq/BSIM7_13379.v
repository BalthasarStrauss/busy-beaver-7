(* BSIM7_13379.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24392623439333 ops=29957155 p=12 *)
Lemma bsim_13379_00 : halts (TM_from_str "1RB1RF_1LC0RA_---1LD_0LE0LC_1LA1LB_1RG1RA_1RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29957171). vm_cast_no_check (eq_refl (Some true)). Qed.
