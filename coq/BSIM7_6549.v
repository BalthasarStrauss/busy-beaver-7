(* BSIM7_6549.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86849262078 ops=28667239 p=12 *)
Lemma bsim_6549_00 : halts (TM_from_str "1RB0LF_1LC1LD_1RG0RD_1LB1RE_0RD1LA_1LD1LC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28667255). vm_cast_no_check (eq_refl (Some true)). Qed.
