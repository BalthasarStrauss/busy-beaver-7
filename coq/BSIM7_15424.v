(* BSIM7_15424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55878241272 ops=25429710 p=12 *)
Lemma bsim_15424_00 : halts (TM_from_str "1RB0LE_0RC0RA_1LD---_1RA1LG_1RF1LE_1LA1RG_0RE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25429726). vm_cast_no_check (eq_refl (Some true)). Qed.
