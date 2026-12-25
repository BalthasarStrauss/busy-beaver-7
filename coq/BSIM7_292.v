(* BSIM7_292.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 292) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36584622768 ops=23215704 p=12 *)
Lemma bsim_292_00 : halts (TM_from_str "1RB1LD_0RC1LE_1RD1RB_1LA0RB_0LG0LF_1LC0RF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23215720). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=67085636064 ops=24809967 p=12 *)
Lemma bsim_292_01 : halts (TM_from_str "1RB0LE_1LC1RC_0RD1LC_---1RA_1RA1RF_1RE1LG_0RC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24809983). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=2416265789067 ops=26073013 p=12 *)
Lemma bsim_292_02 : halts (TM_from_str "1RB0LF_0RC0RG_0RD1LF_1LE---_1RA0RA_1LA1LB_1RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26073029). vm_cast_no_check (eq_refl (Some true)). Qed.
