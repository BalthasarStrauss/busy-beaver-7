(* BSIM7_17361.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17361) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33010070916452 ops=24324462 p=12 *)
Lemma bsim_17361_00 : halts (TM_from_str "1RB0RB_0RC0LC_1LD0RF_0LE---_1LF1RA_1RE0LG_0RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24324478). vm_cast_no_check (eq_refl (Some true)). Qed.
