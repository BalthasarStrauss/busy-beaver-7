(* BSIM7_11443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31534390741642 ops=47406557 p=12 *)
Lemma bsim_11443_00 : halts (TM_from_str "1RB1LE_0RC1RE_1RD---_1LA0RD_1RF0LE_1RG0RB_1RD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47406573). vm_cast_no_check (eq_refl (Some true)). Qed.
