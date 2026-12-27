(* BSIM7_5874.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44862943958453 ops=36741138 p=12 *)
Lemma bsim_5874_00 : halts (TM_from_str "1RB---_1RC1LF_1RD1RA_1RE1LB_0LB0RG_1RE0LF_0RB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36741154). vm_cast_no_check (eq_refl (Some true)). Qed.
