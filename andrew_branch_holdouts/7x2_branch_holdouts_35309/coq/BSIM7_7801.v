(* BSIM7_7801.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8769599660066085 ops=477105662 p=12 *)
Lemma bsim_7801_00 : halts (TM_from_str "1RB0RA_1LC0RA_---1LD_1LE0LB_0LF0LD_1LG0RD_1RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477105678). vm_cast_no_check (eq_refl (Some true)). Qed.
