(* BSIM7_13327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110318537773 ops=23216719 p=12 *)
Lemma bsim_13327_00 : halts (TM_from_str "1RB0RC_1LC1RG_1LD1RC_1LE0RE_1RB0RF_1LC0LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23216735). vm_cast_no_check (eq_refl (Some true)). Qed.
