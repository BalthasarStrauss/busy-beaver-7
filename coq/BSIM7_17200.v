(* BSIM7_17200.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30999350292250 ops=24014491 p=12 *)
Lemma bsim_17200_00 : halts (TM_from_str "1RB0LB_1LC0RF_0LC1LD_0LE0RA_1RF0LB_1RA0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24014507). vm_cast_no_check (eq_refl (Some true)). Qed.
