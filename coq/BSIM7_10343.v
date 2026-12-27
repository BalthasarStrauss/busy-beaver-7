(* BSIM7_10343.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32939234860324 ops=44069996 p=7 *)
Lemma bsim_10343_00 : halts (TM_from_str "1RB0RC_1LB0LC_1RD1LE_1RA0RD_1RF0LE_1RA1RG_0LE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44070012). vm_cast_no_check (eq_refl (Some true)). Qed.
