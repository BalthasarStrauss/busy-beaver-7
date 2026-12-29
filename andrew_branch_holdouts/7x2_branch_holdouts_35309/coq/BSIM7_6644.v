(* BSIM7_6644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=742671302271 ops=169845008 p=6 *)
Lemma bsim_6644_00 : halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LE1RC_0RF0LE_0LD1RG_0RC1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 169845024). vm_cast_no_check (eq_refl (Some true)). Qed.
