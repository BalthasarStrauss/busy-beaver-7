(* BSIM7_788.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 788) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184684492275 ops=1526277 p=12 *)
Lemma bsim_788_00 : halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0RE1RG_0LB1RA_1LD1RC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597727 ops=1526277 p=12 *)
Lemma bsim_788_01 : halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0RE1RG_0LB1RA_1RA1RC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905718801 ops=1526277 p=12 *)
Lemma bsim_788_02 : halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_1RE1RG_0LA0LB_1RA1RC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.
