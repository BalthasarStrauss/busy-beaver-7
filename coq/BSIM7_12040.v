(* BSIM7_12040.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12040) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=299957629489819 ops=33318377 p=11 *)
Lemma bsim_12040_00 : halts (TM_from_str "1RB0LC_0RC1RG_1RD0RA_0LE0RF_1LC1LE_---0RG_1RB1LD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 33318393). vm_cast_no_check (eq_refl (Some true)). Qed.
