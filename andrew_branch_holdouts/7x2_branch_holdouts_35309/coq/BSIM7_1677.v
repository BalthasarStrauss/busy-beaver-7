(* BSIM7_1677.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1677) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1284041389689 ops=4025344 p=12 *)
Lemma bsim_1677_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_0RE0RG_0LB1RA_1LD1RC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4025360). vm_cast_no_check (eq_refl (Some true)). Qed.
