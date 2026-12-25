(* BSIM7_490.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965077102340 ops=43645496 p=12 *)
Lemma bsim_490_00 : halts (TM_from_str "1RB---_0LC1LF_0RD0RB_1LE0LD_1RF0LG_0RG0RE_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43645512). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=135429379415236 ops=46401227 p=12 *)
Lemma bsim_490_01 : halts (TM_from_str "1RB---_1LC1LD_1RE1LA_1LB0LB_0LD0RF_1RE1RG_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46401243). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1025214269968 ops=48079471 p=12 *)
Lemma bsim_490_02 : halts (TM_from_str "1RB0LA_1LC0RD_0LF1LD_0RE0RG_1RC0LF_1RA0RF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48079487). vm_cast_no_check (eq_refl (Some true)). Qed.
