(* BSIM7_14723.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14723) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31964927466 ops=25750407 p=6 *)
Lemma bsim_14723_00 : halts (TM_from_str "1RB1RE_1RC0RA_1RD0RB_1LE1RC_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25750423). vm_cast_no_check (eq_refl (Some true)). Qed.
