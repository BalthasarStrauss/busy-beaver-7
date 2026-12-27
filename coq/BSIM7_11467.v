(* BSIM7_11467.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=217300026945599 ops=47471706 p=12 *)
Lemma bsim_11467_00 : halts (TM_from_str "1RB---_1RC0LB_0RD0RF_1LD0LE_1RB1RA_1LD0RG_1RF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47471722). vm_cast_no_check (eq_refl (Some true)). Qed.
