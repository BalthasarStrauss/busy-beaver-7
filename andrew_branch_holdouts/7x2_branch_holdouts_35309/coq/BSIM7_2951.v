(* BSIM7_2951.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2951) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36117156918 ops=26151919 p=12 *)
Lemma bsim_2951_00 : halts (TM_from_str "1RB---_1RC1RB_0LD1LF_1RA1LE_0RA0LF_1LC0RG_0LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.
