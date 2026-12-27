(* BSIM7_7183.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7183) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=314244251499800 ops=32384112 p=12 *)
Lemma bsim_7183_00 : halts (TM_from_str "1RB1RB_1RC0LB_0RD0RG_0RE0LG_1LE0LF_0RA0LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32384128). vm_cast_no_check (eq_refl (Some true)). Qed.
