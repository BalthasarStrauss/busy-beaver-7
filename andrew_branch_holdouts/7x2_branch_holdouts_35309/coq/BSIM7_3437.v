(* BSIM7_3437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87013699166848 ops=30682374 p=12 *)
Lemma bsim_3437_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LC0RF_1RD1LA_1LB1RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
