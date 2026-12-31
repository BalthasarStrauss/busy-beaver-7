(* BSIM7_16143.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42522906362 ops=20421454 p=12 *)
Lemma bsim_16143_00 : halts (TM_from_str "1RB1LA_1RC0RE_1RD1LA_1RE0LC_1LF0RD_1LG0LA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20421470). vm_cast_no_check (eq_refl (Some true)). Qed.
