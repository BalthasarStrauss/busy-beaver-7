(* BSIM7_12405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117210543271089 ops=40055784 p=12 *)
Lemma bsim_12405_00 : halts (TM_from_str "1RB1RF_1RC0RG_1RD0LC_0RE0RD_1LE1RF_0RA1LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40055800). vm_cast_no_check (eq_refl (Some true)). Qed.
