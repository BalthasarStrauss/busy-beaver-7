(* BSIM7_12875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155600024463017 ops=33367519 p=12 *)
Lemma bsim_12875_00 : halts (TM_from_str "1RB0RC_1RC0LB_1LD1RG_1RA1RE_---1LF_0LG1LB_0RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33367535). vm_cast_no_check (eq_refl (Some true)). Qed.
