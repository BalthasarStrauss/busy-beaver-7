(* BSIM7_13785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=857663995572 ops=21054524 p=12 *)
Lemma bsim_13785_00 : halts (TM_from_str "1RB1RF_1RC1RC_1LD0RA_0RA0LE_0LG0LC_1RA---_0RC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21054540). vm_cast_no_check (eq_refl (Some true)). Qed.
