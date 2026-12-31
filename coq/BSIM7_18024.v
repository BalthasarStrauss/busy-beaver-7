(* BSIM7_18024.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18024) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25552342481986 ops=20029702 p=12 *)
Lemma bsim_18024_00 : halts (TM_from_str "1RB0RA_1LC0LF_0RD1LD_1LE---_1LF0LF_0LG0RG_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20029718). vm_cast_no_check (eq_refl (Some true)). Qed.
