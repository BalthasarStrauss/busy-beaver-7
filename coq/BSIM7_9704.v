(* BSIM7_9704.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9704) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140898164736834 ops=37460372 p=7 *)
Lemma bsim_9704_00 : halts (TM_from_str "1RB1RF_1RC1RG_1LD0LE_1RF1LE_1RF0LC_0LF0RA_---0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37460388). vm_cast_no_check (eq_refl (Some true)). Qed.
