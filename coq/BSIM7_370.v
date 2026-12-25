(* BSIM7_370.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=256975381067793 ops=37213591 p=12 *)
Lemma bsim_370_00 : halts (TM_from_str "1RB1RG_1LC0RF_0RD0LD_1LE1LA_1LA---_1RC0RA_0LG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37213607). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=67785792826007 ops=39749795 p=12 *)
Lemma bsim_370_01 : halts (TM_from_str "1RB1LE_0LC0RD_1LA1LD_0RA1LA_1LF0LG_0LB---_1LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39749811). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=592636862803469 ops=42664123 p=10 *)
Lemma bsim_370_02 : halts (TM_from_str "1RB1RD_0LC0RC_0LE1LD_1RE0LB_1LD0RF_1RA0RG_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42664139). vm_cast_no_check (eq_refl (Some true)). Qed.
