(* BSIM7_1945.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1945) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61137070338945 ops=28132230 p=7 *)
Lemma bsim_1945_00 : halts (TM_from_str "1RB0RA_1LC0LC_1LD1RD_1RA0LE_0LF1LE_1LB0LG_---1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 28132246). vm_cast_no_check (eq_refl (Some true)). Qed.
