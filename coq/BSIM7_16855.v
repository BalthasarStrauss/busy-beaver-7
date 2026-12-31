(* BSIM7_16855.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20068200973080 ops=23190389 p=10 *)
Lemma bsim_16855_00 : halts (TM_from_str "1RB1RG_1RC1RF_1RD---_1RE0RA_0LB1LE_0LE0RF_0RF1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23190405). vm_cast_no_check (eq_refl (Some true)). Qed.
