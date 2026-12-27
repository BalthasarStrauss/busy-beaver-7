(* BSIM7_10099.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10099) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23993829986299 ops=26024106 p=12 *)
Lemma bsim_10099_00 : halts (TM_from_str "1RB0RD_1LC1RF_1LD1LC_1RE0LC_---1RA_1RB0RG_1RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26024122). vm_cast_no_check (eq_refl (Some true)). Qed.
