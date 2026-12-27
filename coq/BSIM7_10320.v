(* BSIM7_10320.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92649758725606 ops=44016505 p=12 *)
Lemma bsim_10320_00 : halts (TM_from_str "1RB1LE_0RC1RE_1LC1LD_1RB0LD_1RB1RF_1RG0RB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44016521). vm_cast_no_check (eq_refl (Some true)). Qed.
