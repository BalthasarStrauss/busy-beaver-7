(* BSIM7_2140.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49723363289488 ops=30334055 p=12 *)
Lemma bsim_2140_00 : halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1RE1LC_0RB1RE_1LD0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30334071). vm_cast_no_check (eq_refl (Some true)). Qed.
