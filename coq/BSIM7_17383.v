(* BSIM7_17383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=204332413308817 ops=20505244 p=12 *)
Lemma bsim_17383_00 : halts (TM_from_str "1RB0LE_1RC1RF_1LC0RD_0RA1LE_1LA1LB_0RG0LE_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20505260). vm_cast_no_check (eq_refl (Some true)). Qed.
