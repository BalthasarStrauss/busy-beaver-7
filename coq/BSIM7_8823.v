(* BSIM7_8823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70937415266600 ops=40701527 p=7 *)
Lemma bsim_8823_00 : halts (TM_from_str "1RB0RB_1LC0RD_1RA1LD_1LE0RD_1LF---_0LG1RA_0LB1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40701543). vm_cast_no_check (eq_refl (Some true)). Qed.
