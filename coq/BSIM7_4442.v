(* BSIM7_4442.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4442) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54182469356 ops=26434207 p=12 *)
Lemma bsim_4442_00 : halts (TM_from_str "1RB0LE_1RC1RB_0LD1LE_0RA1LA_1LC0RF_---1RG_0RC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26434223). vm_cast_no_check (eq_refl (Some true)). Qed.
