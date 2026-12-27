(* BSIM7_2418.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2418) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66275674772 ops=33414495 p=12 *)
Lemma bsim_2418_00 : halts (TM_from_str "1RB0LD_1LC0LG_0RD0LB_0RF1LE_1LD0RA_1RE1RF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33414511). vm_cast_no_check (eq_refl (Some true)). Qed.
