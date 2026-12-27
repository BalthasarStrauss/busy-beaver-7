(* BSIM7_5061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136084717013887 ops=33114683 p=8 *)
Lemma bsim_5061_00 : halts (TM_from_str "1RB---_0LC0LG_1RD0LB_0RE1RD_1RF0RC_1LB0RG_1LC1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33114699). vm_cast_no_check (eq_refl (Some true)). Qed.
