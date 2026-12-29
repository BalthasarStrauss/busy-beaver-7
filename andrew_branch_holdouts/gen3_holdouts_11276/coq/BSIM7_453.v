(* BSIM7_453.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 453) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13258581936186 ops=6845471 p=12 *)
Lemma bsim_453_00 : halts (TM_from_str "1RB1RG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RB0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6845487). vm_cast_no_check (eq_refl (Some true)). Qed.
