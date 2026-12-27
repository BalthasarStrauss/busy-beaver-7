(* BSIM7_6256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142216094803682 ops=20306528 p=12 *)
Lemma bsim_6256_00 : halts (TM_from_str "1RB1LG_1RC1RB_0RD1RE_0LE1RD_1LF0RG_---0LA_1RB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
