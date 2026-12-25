(* BSIM7_977.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75848547105 ops=30036496 p=12 *)
Lemma bsim_977_00 : halts (TM_from_str "1RB0RG_0LC1RA_1LD1LB_1RE1LC_0RA1RF_0LB---_1RC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30036512). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=154013728352 ops=30133841 p=12 *)
Lemma bsim_977_01 : halts (TM_from_str "1RB1RC_1LC1LF_1RD1LB_---1RE_0RA0RF_1LG0LF_0RD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30133857). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=25376287007328 ops=30147064 p=12 *)
Lemma bsim_977_02 : halts (TM_from_str "1RB1LA_1RC0LF_0RD1RF_1RE1LD_1LA0RG_---0LA_0LG1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30147080). vm_cast_no_check (eq_refl (Some true)). Qed.
