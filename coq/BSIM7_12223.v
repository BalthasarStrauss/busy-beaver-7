(* BSIM7_12223.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30325604912322 ops=39039995 p=9 *)
Lemma bsim_12223_00 : halts (TM_from_str "1RB0LC_1RC1RG_1LD1LA_1RE1LA_---1RF_0RB1RD_1RF1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 39040011). vm_cast_no_check (eq_refl (Some true)). Qed.
