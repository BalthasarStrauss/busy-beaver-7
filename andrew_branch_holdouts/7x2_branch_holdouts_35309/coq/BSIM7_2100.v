(* BSIM7_2100.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10187187986 ops=8526190 p=12 *)
Lemma bsim_2100_00 : halts (TM_from_str "1RB---_0LC1RF_1LD1RC_1RE1LB_1LG0RC_0RD0RB_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8526206). vm_cast_no_check (eq_refl (Some true)). Qed.
