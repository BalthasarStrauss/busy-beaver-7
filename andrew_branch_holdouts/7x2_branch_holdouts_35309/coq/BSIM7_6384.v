(* BSIM7_6384.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=430474515266 ops=117887975 p=6 *)
Lemma bsim_6384_00 : halts (TM_from_str "1RB---_0LC1RF_1LE1RD_1RC0RG_0RB0LE_0RD1RA_1RD1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 117887991). vm_cast_no_check (eq_refl (Some true)). Qed.
