(* BSIM7_194.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 194) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=391646578753291 ops=96479354 p=12 *)
Lemma bsim_194_00 : halts (TM_from_str "1RB0RG_1RC1RD_1RD---_0RE0LF_1LF1RG_0LG0LF_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96479370). vm_cast_no_check (eq_refl (Some true)). Qed.
