(* BSIM7_14555.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26689576848650 ops=25355012 p=12 *)
Lemma bsim_14555_00 : halts (TM_from_str "1RB0RG_1LC1RE_1LA1LD_0LC0LD_0RF0RC_1RA1RF_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25355028). vm_cast_no_check (eq_refl (Some true)). Qed.
