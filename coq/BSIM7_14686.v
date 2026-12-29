(* BSIM7_14686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110318537767 ops=23216719 p=12 *)
Lemma bsim_14686_00 : halts (TM_from_str "1RB0RE_1RC1RF_1LD1RC_1LA0RA_1LC0LC_---1RG_1RB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23216735). vm_cast_no_check (eq_refl (Some true)). Qed.
