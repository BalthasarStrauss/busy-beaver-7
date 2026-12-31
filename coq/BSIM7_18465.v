(* BSIM7_18465.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18465) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24828497077883 ops=23369526 p=8 *)
Lemma bsim_18465_00 : halts (TM_from_str "1RB0LC_1LA0RA_1RD0LA_0RE---_1RA1RF_1RG0RF_1LC1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23369542). vm_cast_no_check (eq_refl (Some true)). Qed.
