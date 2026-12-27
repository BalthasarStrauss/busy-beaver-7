(* BSIM7_7700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16416366742685 ops=28267521 p=12 *)
Lemma bsim_7700_00 : halts (TM_from_str "1RB1LC_1LA---_1RD0LA_1RF0RE_1RA1RF_0LC1RG_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28267537). vm_cast_no_check (eq_refl (Some true)). Qed.
