(* BSIM7_6851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7290678943967 ops=27095668 p=12 *)
Lemma bsim_6851_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LG0LE_1LA0RG_1RA---_0RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27095684). vm_cast_no_check (eq_refl (Some true)). Qed.
