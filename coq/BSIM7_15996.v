(* BSIM7_15996.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15996) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=196859525616776 ops=23738209 p=12 *)
Lemma bsim_15996_00 : halts (TM_from_str "1RB0LA_0LC0RE_1RA1RD_1RE1RC_1LF0RD_---1LG_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23738225). vm_cast_no_check (eq_refl (Some true)). Qed.
