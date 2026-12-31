(* BSIM7_16568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17471936463709 ops=21471867 p=12 *)
Lemma bsim_16568_00 : halts (TM_from_str "1RB1RF_1RC1LF_1LD0LC_1RE0LC_0LB1RD_0RA1RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21471883). vm_cast_no_check (eq_refl (Some true)). Qed.
