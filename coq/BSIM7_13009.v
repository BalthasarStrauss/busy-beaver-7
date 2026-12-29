(* BSIM7_13009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43600725836 ops=26634668 p=12 *)
Lemma bsim_13009_00 : halts (TM_from_str "1RB1RG_1RC0RC_1LD1RE_0RC1LD_---0RF_1RA1LG_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26634684). vm_cast_no_check (eq_refl (Some true)). Qed.
