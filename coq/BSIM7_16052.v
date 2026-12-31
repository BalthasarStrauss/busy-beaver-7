(* BSIM7_16052.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16052) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37739920823 ops=21184901 p=12 *)
Lemma bsim_16052_00 : halts (TM_from_str "1RB0RB_1LC0LF_1LD1RC_0LA0RE_0LF1RD_1LB1LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21184917). vm_cast_no_check (eq_refl (Some true)). Qed.
