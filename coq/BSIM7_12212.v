(* BSIM7_12212.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12212) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23308482887 ops=38406624 p=6 *)
Lemma bsim_12212_00 : halts (TM_from_str "1RB0LF_1RC0RF_0RD1LE_1LB1RE_1RA0LF_0LG0LC_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38406640). vm_cast_no_check (eq_refl (Some true)). Qed.
