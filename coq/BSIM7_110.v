(* BSIM7_110.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45631117368019 ops=27439095 p=12 *)
Lemma bsim_110_00 : halts (TM_from_str "1RB---_1LC1LD_0LF1LA_1RE0LE_0RB0RE_1LG0LF_1LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27439111). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=53845861851 ops=32024466 p=7 *)
Lemma bsim_110_01 : halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1LE0RF_1LF0LC_0LG1LE_1LB0LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 32024482). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211499389686541 ops=33111172 p=12 *)
Lemma bsim_110_02 : halts (TM_from_str "1RB1LG_1LC1LF_1RD0LC_1RE0RD_1LB0LC_0LA1LB_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33111188). vm_cast_no_check (eq_refl (Some true)). Qed.
