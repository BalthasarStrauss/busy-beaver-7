(* BSIM7_10725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=297765894918513 ops=44911221 p=12 *)
Lemma bsim_10725_00 : halts (TM_from_str "1RB0RB_1LC1LF_1LD0LC_0RD0LE_0LF1LG_1RF0RA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44911237). vm_cast_no_check (eq_refl (Some true)). Qed.
