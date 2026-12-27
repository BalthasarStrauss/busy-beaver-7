(* BSIM7_3833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22682101123 ops=26884340 p=6 *)
Lemma bsim_3833_00 : halts (TM_from_str "1RB1RD_1LC0RG_1LD1RC_0LF0LE_0LD0LC_1RF1RG_1RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26884356). vm_cast_no_check (eq_refl (Some true)). Qed.
