(* BSIM7_6808.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=12607283403 ops=215144565 p=7 *)
Lemma bsim_6808_00 : ~ halts (TM_from_str "1RB0RD_1RC0RF_1RD1RG_1LE1RD_0RA0LF_1LA0LE_---0LE") c0.
Proof. apply (accel_nonhalts _ 7 (N.to_nat 200000) 215144581). vm_cast_no_check (eq_refl (Some false)). Qed.
