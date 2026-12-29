(* BSIM7_11786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20973652961021 ops=23058676 p=8 *)
Lemma bsim_11786_00 : halts (TM_from_str "1RB1RG_1RC0RG_1LD1RA_1RF0LE_0LD1LE_1RG---_1LF1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23058692). vm_cast_no_check (eq_refl (Some true)). Qed.
