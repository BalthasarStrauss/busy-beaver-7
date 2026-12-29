(* BSIM7_1930.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2407535547021 ops=7706553 p=12 *)
Lemma bsim_1930_00 : halts (TM_from_str "1RB---_1LC1RA_1RE1LD_0LC0LD_1RF1RB_0RG0LG_1LD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7706569). vm_cast_no_check (eq_refl (Some true)). Qed.
