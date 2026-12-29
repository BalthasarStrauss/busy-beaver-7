(* BSIM7_7513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16585131392 ops=369864243 p=8 *)
Lemma bsim_7513_00 : halts (TM_from_str "1RB0LA_1RC0RB_0LD0RA_1LE1RD_1RF0LC_---1RG_1RE0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 369864259). vm_cast_no_check (eq_refl (Some true)). Qed.
