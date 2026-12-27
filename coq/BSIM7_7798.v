(* BSIM7_7798.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082524046481 ops=30827357 p=12 *)
Lemma bsim_7798_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RF_1RA0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30827373). vm_cast_no_check (eq_refl (Some true)). Qed.
