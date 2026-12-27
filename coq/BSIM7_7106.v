(* BSIM7_7106.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7106) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27504031956441 ops=22863320 p=12 *)
Lemma bsim_7106_00 : halts (TM_from_str "1RB---_1LC1LB_0RD0LB_0RF0LE_1RE0RC_1RG1RF_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22863336). vm_cast_no_check (eq_refl (Some true)). Qed.
