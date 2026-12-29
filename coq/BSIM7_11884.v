(* BSIM7_11884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10678241774617 ops=32104767 p=12 *)
Lemma bsim_11884_00 : halts (TM_from_str "1RB1RC_1LC0LE_1RA0RD_1RB0LE_1RF1LF_1LG0RA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32104783). vm_cast_no_check (eq_refl (Some true)). Qed.
