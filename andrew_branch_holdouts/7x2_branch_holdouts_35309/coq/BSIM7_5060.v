(* BSIM7_5060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=329698444318157 ops=70668036 p=12 *)
Lemma bsim_5060_00 : halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0RE0RG_0LB1RA_1RA1RC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70668052). vm_cast_no_check (eq_refl (Some true)). Qed.
