(* BSIM7_3264.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3264) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72686139160 ops=33353549 p=12 *)
Lemma bsim_3264_00 : halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LB_1RF1LG_1RB1RE_0LB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33353565). vm_cast_no_check (eq_refl (Some true)). Qed.
