(* BSIM7_15192.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=255334887039354 ops=26290872 p=10 *)
Lemma bsim_15192_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0RC_1LE1RG_1LA0LE_1RD0LF_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26290888). vm_cast_no_check (eq_refl (Some true)). Qed.
