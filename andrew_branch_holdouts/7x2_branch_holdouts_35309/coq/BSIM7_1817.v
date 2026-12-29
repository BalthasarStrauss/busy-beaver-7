(* BSIM7_1817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1628924368983 ops=5999515 p=12 *)
Lemma bsim_1817_00 : halts (TM_from_str "1RB1LA_1LC1RF_0LD0LC_0RE1RB_1RF1LB_0RA1RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 5999531). vm_cast_no_check (eq_refl (Some true)). Qed.
