(* BSIM7_7031.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7031) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25542572734 ops=246051290 p=12 *)
Lemma bsim_7031_00 : halts (TM_from_str "1RB0RF_1LC0LE_1RD0LD_1LB0LB_1RE0RA_1RG0RB_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 246051306). vm_cast_no_check (eq_refl (Some true)). Qed.
