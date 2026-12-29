(* BSIM7_14509.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14509) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15919792685553 ops=22135642 p=9 *)
Lemma bsim_14509_00 : halts (TM_from_str "1RB1RD_1RC0LC_1LD1RG_1LG1RE_---1LF_1LB0LF_0RA0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135658). vm_cast_no_check (eq_refl (Some true)). Qed.
