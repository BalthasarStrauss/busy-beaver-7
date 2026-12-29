(* BSIM7_12140.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5573607341966 ops=27986434 p=12 *)
Lemma bsim_12140_00 : halts (TM_from_str "1RB0RG_1RC0RA_0RD1RD_1LE1RA_0LF0LE_1RA1LE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27986450). vm_cast_no_check (eq_refl (Some true)). Qed.
