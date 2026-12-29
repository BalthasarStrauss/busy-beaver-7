(* BSIM7_13082.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13082) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85788043451602 ops=35273774 p=12 *)
Lemma bsim_13082_00 : halts (TM_from_str "1RB0LB_1RC0RF_1LD1RE_0LF1LC_---0LD_1RG0LG_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35273790). vm_cast_no_check (eq_refl (Some true)). Qed.
