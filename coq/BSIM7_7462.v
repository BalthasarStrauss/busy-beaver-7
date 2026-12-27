(* BSIM7_7462.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7462) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1203622589087 ops=22591402 p=12 *)
Lemma bsim_7462_00 : halts (TM_from_str "1RB0RA_1RC0RD_1LD1LE_1RF0RC_0LC0LE_1RA1LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22591418). vm_cast_no_check (eq_refl (Some true)). Qed.
