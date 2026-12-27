(* BSIM7_7710.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86849262077 ops=28659308 p=12 *)
Lemma bsim_7710_00 : halts (TM_from_str "1RB0RF_0LC1RA_1RD1LB_1RE1RC_1LG0LC_1RC1RE_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28659324). vm_cast_no_check (eq_refl (Some true)). Qed.
