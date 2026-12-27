(* BSIM7_3509.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3509) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52617266992 ops=25633862 p=12 *)
Lemma bsim_3509_00 : halts (TM_from_str "1RB0RF_0RC1RG_0LD0LG_1LE0LG_---1RF_0RC1LF_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
