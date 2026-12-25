(* BSIM7_207.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1714059636509 ops=30138114 p=7 *)
Lemma bsim_207_00 : halts (TM_from_str "1RB0RA_0LC---_0LA1LD_1LE0LD_1RF1LC_1LB0RG_0RF1LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30138130). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=88209631519358 ops=39698683 p=12 *)
Lemma bsim_207_01 : halts (TM_from_str "1RB0LD_1LC1RB_1RD0LB_1LA1RE_0RF1RG_---1RD_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39698699). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=80942609353 ops=44570660 p=12 *)
Lemma bsim_207_02 : halts (TM_from_str "1RB0LD_1RC0RD_0LA0RE_1LC1LD_1RG1RF_1LD1LC_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44570676). vm_cast_no_check (eq_refl (Some true)). Qed.
