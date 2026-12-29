(* BSIM7_7808.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3906316071999133 ops=483753406 p=12 *)
Lemma bsim_7808_00 : halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_1RE1LF_1RA0LD_1RC1LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 483753422). vm_cast_no_check (eq_refl (Some true)). Qed.
