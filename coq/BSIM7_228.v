(* BSIM7_228.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 228) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17579438179881 ops=36255199 p=12 *)
Lemma bsim_228_00 : halts (TM_from_str "1RB0RB_1RC1RF_1LD0RE_1LE0LC_1RA0LD_1RC1RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36255215). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=139636426298640 ops=47911951 p=12 *)
Lemma bsim_228_01 : halts (TM_from_str "1RB1RE_1LC1LF_0LA1LD_0RE0LG_1RA0RB_0RA1LB_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47911967). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=512625634256 ops=48743248 p=12 *)
Lemma bsim_228_02 : halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LD0LE_0LF0RF_0LB0RA_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.
