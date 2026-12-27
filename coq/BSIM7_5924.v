(* BSIM7_5924.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5924) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19370080413535 ops=21356924 p=12 *)
Lemma bsim_5924_00 : halts (TM_from_str "1RB---_0LC1LB_1LD0LB_1RE1LG_0RA1RF_1RG0LB_1RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21356940). vm_cast_no_check (eq_refl (Some true)). Qed.
