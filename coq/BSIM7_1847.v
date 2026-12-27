(* BSIM7_1847.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1847) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14682340085354 ops=26916486 p=12 *)
Lemma bsim_1847_00 : halts (TM_from_str "1RB0LF_0RC1RF_0RD0RE_1LD0LA_1RA0RC_0LG0LF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26916502). vm_cast_no_check (eq_refl (Some true)). Qed.
