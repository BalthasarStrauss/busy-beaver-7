(* BSIM7_18520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50628679950 ops=23468449 p=8 *)
Lemma bsim_18520_00 : halts (TM_from_str "1RB0RA_1RC1LB_1LD1RG_1LA1LE_---0LF_0LC0RG_0LF0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23468465). vm_cast_no_check (eq_refl (Some true)). Qed.
