(* BSIM7_3520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54220346727 ops=30924475 p=12 *)
Lemma bsim_3520_00 : halts (TM_from_str "1RB0LE_1RC1RA_1LD---_1LE1LD_1LF1LA_1RG0RB_0LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30924491). vm_cast_no_check (eq_refl (Some true)). Qed.
