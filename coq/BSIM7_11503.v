(* BSIM7_11503.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51873370067 ops=22285430 p=10 *)
Lemma bsim_11503_00 : halts (TM_from_str "1RB1RF_0LC0RA_1LF1RD_0RE0LG_1RC1LE_---0LE_1LA1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22285446). vm_cast_no_check (eq_refl (Some true)). Qed.
