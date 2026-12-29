(* BSIM7_13010.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13010) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63529956375661 ops=26639358 p=12 *)
Lemma bsim_13010_00 : halts (TM_from_str "1RB0LE_1RC0RA_0RD1RF_1RE0LB_1LA0LE_1RG---_0LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26639374). vm_cast_no_check (eq_refl (Some true)). Qed.
