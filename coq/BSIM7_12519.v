(* BSIM7_12519.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12519) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3905912279731 ops=31043416 p=6 *)
Lemma bsim_12519_00 : halts (TM_from_str "1RB0RG_1RC1RF_1RD0RA_1LE---_1LA1LE_0LC1RB_0RF0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31043432). vm_cast_no_check (eq_refl (Some true)). Qed.
