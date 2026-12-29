(* BSIM7_4865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=174825893661 ops=64964321 p=6 *)
Lemma bsim_4865_00 : halts (TM_from_str "1RB---_0LC1RF_1LE1RD_1RC0RG_0RB0LE_0RD0RA_1RD0RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 64964337). vm_cast_no_check (eq_refl (Some true)). Qed.
