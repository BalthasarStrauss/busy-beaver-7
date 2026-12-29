(* BSIM7_2867.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35113209576 ops=25633862 p=12 *)
Lemma bsim_2867_00 : halts (TM_from_str "1RB0RE_1RC1RG_0LD1RB_---1LE_0RF1LE_1LC0LG_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
