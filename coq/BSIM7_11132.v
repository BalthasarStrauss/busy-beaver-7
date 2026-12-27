(* BSIM7_11132.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139610584976 ops=38674331 p=12 *)
Lemma bsim_11132_00 : halts (TM_from_str "1RB0LB_1LC1RF_---0RD_1LA1LE_1LD0RG_0RA1RF_1RF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38674347). vm_cast_no_check (eq_refl (Some true)). Qed.
