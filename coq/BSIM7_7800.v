(* BSIM7_7800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35744996183294 ops=30850917 p=12 *)
Lemma bsim_7800_00 : halts (TM_from_str "1RB1RG_1RC0RA_0RD1RB_1RE---_1LF1LE_1LA0LE_0RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30850933). vm_cast_no_check (eq_refl (Some true)). Qed.
