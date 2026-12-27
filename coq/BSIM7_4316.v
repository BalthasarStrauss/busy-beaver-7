(* BSIM7_4316.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4316) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31971819268 ops=25750407 p=6 *)
Lemma bsim_4316_00 : halts (TM_from_str "1RB1RE_1RC0RA_1RD0RB_1LE1RC_0RF0LE_0LD1RG_1LD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25750423). vm_cast_no_check (eq_refl (Some true)). Qed.
