(* BSIM7_14823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21527293189093 ops=26040315 p=7 *)
Lemma bsim_14823_00 : halts (TM_from_str "1RB1LG_1LC1RF_1RE0LD_1LC0LD_---0RA_0RG1RC_0RB1LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26040331). vm_cast_no_check (eq_refl (Some true)). Qed.
