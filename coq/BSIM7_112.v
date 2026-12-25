(* BSIM7_112.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=683497141418 ops=48110405 p=12 *)
Lemma bsim_112_00 : halts (TM_from_str "1RB0RA_0RC1LB_0LD0RA_1RE1LB_0LF---_0LC1LG_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=84716203088 ops=48370847 p=12 *)
Lemma bsim_112_01 : halts (TM_from_str "1RB1LC_1LC0RA_0LC0LD_1RE1RF_0RD0LG_0RB---_1LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48370863). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=422212850952152 ops=52559970 p=12 *)
Lemma bsim_112_02 : halts (TM_from_str "1RB0LE_1RC---_1RD1RG_1LA0RF_0LA1RD_1RC0RE_0RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52559986). vm_cast_no_check (eq_refl (Some true)). Qed.
