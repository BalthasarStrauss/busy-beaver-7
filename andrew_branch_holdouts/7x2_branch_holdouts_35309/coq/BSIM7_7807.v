(* BSIM7_7807.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7807) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3906316071999276 ops=482647603 p=12 *)
Lemma bsim_7807_00 : halts (TM_from_str "1RB0LE_1RC0RA_1LD0RB_0LE0LC_1RA1LF_1RD1LG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 482647619). vm_cast_no_check (eq_refl (Some true)). Qed.
