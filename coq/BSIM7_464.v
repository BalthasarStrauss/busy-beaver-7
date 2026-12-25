(* BSIM7_464.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22100110691 ops=38527234 p=12 *)
Lemma bsim_464_00 : halts (TM_from_str "1RB1RD_1RC1LF_0LA0RB_1RE---_1LB1RE_0RA0LG_1LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38527250). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=349774431839 ops=39999794 p=12 *)
Lemma bsim_464_01 : halts (TM_from_str "1RB1RA_1LC0LD_1RE0RD_1LA1LB_1RG0RF_0RC1RF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39999810). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=598084085158 ops=48110405 p=12 *)
Lemma bsim_464_02 : halts (TM_from_str "1RB1LB_0RC1LB_0LD0RA_1LE1RG_1RC0LF_0LG---_0LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.
