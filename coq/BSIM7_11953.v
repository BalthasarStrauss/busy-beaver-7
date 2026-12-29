(* BSIM7_11953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28432723497413 ops=22856545 p=12 *)
Lemma bsim_11953_00 : halts (TM_from_str "1RB1LE_0RC1RF_1RD1RF_0LA1RD_0LD1LF_0LG0RA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22856561). vm_cast_no_check (eq_refl (Some true)). Qed.
