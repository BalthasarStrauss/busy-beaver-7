(* BSIM7_3555.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61371370162047 ops=31979431 p=7 *)
Lemma bsim_3555_00 : halts (TM_from_str "1RB---_1LC0LC_1RD1LC_1RE1LB_1RG0RF_1RE0RB_1RA1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31979447). vm_cast_no_check (eq_refl (Some true)). Qed.
