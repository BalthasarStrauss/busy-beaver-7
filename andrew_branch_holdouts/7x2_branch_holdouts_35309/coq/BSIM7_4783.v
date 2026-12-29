(* BSIM7_4783.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4783) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133627801587910 ops=61766530 p=7 *)
Lemma bsim_4783_00 : halts (TM_from_str "1RB---_1RC1RG_0RD1LE_1RE1RF_1LC0LE_0RB1RF_0RA1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 61766546). vm_cast_no_check (eq_refl (Some true)). Qed.
