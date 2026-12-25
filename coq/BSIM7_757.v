(* BSIM7_757.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 757) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117551138648957 ops=37198208 p=7 *)
Lemma bsim_757_00 : halts (TM_from_str "1RB1RC_1LC0LB_1RD1LB_1RF0RE_1RG0RA_0LG---_1LC0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37198224). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61600422614851 ops=37209541 p=12 *)
Lemma bsim_757_01 : halts (TM_from_str "1RB1RA_1RC0RE_1LD1LC_0RA0LC_1RF1RD_0RG1LB_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37209557). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39153354111123 ops=37310056 p=10 *)
Lemma bsim_757_02 : halts (TM_from_str "1RB0RE_1RC1LD_1RD1LA_1LB0LD_---1RF_0RG1RF_1RA1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37310072). vm_cast_no_check (eq_refl (Some true)). Qed.
