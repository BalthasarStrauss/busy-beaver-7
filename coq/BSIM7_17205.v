(* BSIM7_17205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37552060627414 ops=24049374 p=12 *)
Lemma bsim_17205_00 : halts (TM_from_str "1RB1LE_1LC0RG_1RD0LC_0RE0RB_1LB1RF_1RE0RA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24049390). vm_cast_no_check (eq_refl (Some true)). Qed.
