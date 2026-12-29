(* BSIM7_2101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10187187984 ops=8526190 p=12 *)
Lemma bsim_2101_00 : halts (TM_from_str "1RB---_1LC1RB_1RE1LD_0LB1RF_1LG0RB_0RC0RD_0RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8526206). vm_cast_no_check (eq_refl (Some true)). Qed.
