(* BSIM7_8226.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8226) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58916816202 ops=38523032 p=12 *)
Lemma bsim_8226_00 : halts (TM_from_str "1RB0RF_1RC0LG_1LD1RB_1RA1LE_0LC1LC_---1RA_0RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38523048). vm_cast_no_check (eq_refl (Some true)). Qed.
