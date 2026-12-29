(* BSIM7_13312.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61572718265166 ops=22086644 p=12 *)
Lemma bsim_13312_00 : halts (TM_from_str "1RB1RD_1RC0RA_1LD1RF_0RG1RE_---1LC_1RA1LG_1LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086660). vm_cast_no_check (eq_refl (Some true)). Qed.
