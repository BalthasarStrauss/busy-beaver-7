(* BSIM7_14515.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14515) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22949055997416 ops=22586389 p=12 *)
Lemma bsim_14515_00 : halts (TM_from_str "1RB0RE_1RC0LB_0RD1RA_1LD1RA_1RF1LF_1LB1RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22586405). vm_cast_no_check (eq_refl (Some true)). Qed.
