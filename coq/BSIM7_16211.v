(* BSIM7_16211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69994248916779 ops=20880500 p=12 *)
Lemma bsim_16211_00 : halts (TM_from_str "1RB0RD_1RC1RD_1LD0RG_1LF0LE_1LC0LB_1RA0LB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20880516). vm_cast_no_check (eq_refl (Some true)). Qed.
