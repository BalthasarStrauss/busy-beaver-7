(* BSIM7_14273.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14273) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44155235323 ops=24750205 p=6 *)
Lemma bsim_14273_00 : halts (TM_from_str "1RB0RF_1RC1LF_0LD0RG_0RB1LE_0LA0LF_0LC1LF_1RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24750221). vm_cast_no_check (eq_refl (Some true)). Qed.
