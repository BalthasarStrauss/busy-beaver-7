(* BSIM7_17970.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17970) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=241862844547710 ops=20505243 p=12 *)
Lemma bsim_17970_00 : halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_1RA1LA_0LD1LB_0RA0LB_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20505259). vm_cast_no_check (eq_refl (Some true)). Qed.
