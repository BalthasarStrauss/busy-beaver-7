(* BSIM7_12135.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72247395548 ops=27228239 p=12 *)
Lemma bsim_12135_00 : halts (TM_from_str "1RB0RB_1LC1LD_0RB0LB_1RE1LF_0RE0RA_0LD1LG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27228255). vm_cast_no_check (eq_refl (Some true)). Qed.
