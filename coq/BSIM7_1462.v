(* BSIM7_1462.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1462) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26025059860 ops=23705243 p=12 *)
Lemma bsim_1462_00 : halts (TM_from_str "1RB1RG_1RC1LE_1LD0RB_---1LC_0LF1RC_1RG1LE_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23705259). vm_cast_no_check (eq_refl (Some true)). Qed.
