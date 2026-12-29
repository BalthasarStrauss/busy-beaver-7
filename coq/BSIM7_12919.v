(* BSIM7_12919.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30277519538741 ops=40496493 p=8 *)
Lemma bsim_12919_00 : halts (TM_from_str "1RB0LD_1RC1RF_0LD1RF_1RE1LD_0RA1LA_1RG0RC_---1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496509). vm_cast_no_check (eq_refl (Some true)). Qed.
