(* BSIM7_2441.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2441) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53760140405 ops=33719010 p=12 *)
Lemma bsim_2441_00 : halts (TM_from_str "1RB0LE_1LC1RG_1RF0LD_1LE1LB_0RD1RC_0RD1RE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33719026). vm_cast_no_check (eq_refl (Some true)). Qed.
