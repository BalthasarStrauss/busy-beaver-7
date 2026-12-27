(* BSIM7_2508.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64758862566751 ops=34483209 p=4 *)
Lemma bsim_2508_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LD1LC_1LE0LB_0RF0LF_1RB0LG_1RE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 34483225). vm_cast_no_check (eq_refl (Some true)). Qed.
