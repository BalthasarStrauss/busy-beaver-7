(* BSIM7_1972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2854633927957 ops=7942415 p=12 *)
Lemma bsim_1972_00 : halts (TM_from_str "1RB0RA_0LC0LE_0LD1LC_1RA1LF_---0RD_1LC1LG_0LB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7942431). vm_cast_no_check (eq_refl (Some true)). Qed.
