(* BSIM7_8993.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42753204044260 ops=41322487 p=12 *)
Lemma bsim_8993_00 : halts (TM_from_str "1RB0LE_0RC1RD_1LD---_0RA1RF_1LA1LE_1RG0RA_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41322503). vm_cast_no_check (eq_refl (Some true)). Qed.
