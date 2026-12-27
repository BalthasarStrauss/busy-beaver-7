(* BSIM7_7543.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7543) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46326851391 ops=24125373 p=8 *)
Lemma bsim_7543_00 : halts (TM_from_str "1RB1RC_1RC0RD_1LD0RA_0LE0LC_0RB1LF_0LG0LB_---0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24125389). vm_cast_no_check (eq_refl (Some true)). Qed.
