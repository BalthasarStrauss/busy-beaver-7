(* BSIM7_10537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22376494649 ops=20938580 p=7 *)
Lemma bsim_10537_00 : halts (TM_from_str "1RB1RG_1RC0RB_1LD1RE_0LF0LC_1LD1RF_1RA0RD_---0RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20938596). vm_cast_no_check (eq_refl (Some true)). Qed.
