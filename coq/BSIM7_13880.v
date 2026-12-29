(* BSIM7_13880.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13880) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17194186542699 ops=20943154 p=12 *)
Lemma bsim_13880_00 : halts (TM_from_str "1RB0LE_1RC0RF_1RD0RA_1LE1RB_0LA1LE_0RG1RB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20943170). vm_cast_no_check (eq_refl (Some true)). Qed.
