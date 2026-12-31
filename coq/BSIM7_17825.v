(* BSIM7_17825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16429262996350 ops=23926764 p=12 *)
Lemma bsim_17825_00 : halts (TM_from_str "1RB1RC_0RC0RG_1LC0RD_0RE0LE_1LD0LF_1RG0LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926780). vm_cast_no_check (eq_refl (Some true)). Qed.
