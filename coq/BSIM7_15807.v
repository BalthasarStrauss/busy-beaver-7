(* BSIM7_15807.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15807) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54137104023 ops=26147761 p=12 *)
Lemma bsim_15807_00 : halts (TM_from_str "1RB1RA_1LC1RF_0LE1RD_0RB0RB_---0LF_1LG0LC_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.
