(* BSIM7_025.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 25) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586313291778 ops=30943983 p=12 *)
Lemma bsim_025_00 : halts (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_1RG---_0LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30943999). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=63065224888 ops=31033087 p=12 *)
Lemma bsim_025_01 : halts (TM_from_str "1RB1LE_1RC---_0RD1LF_1RE1RC_0LC1RD_1LA0LG_1RE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31033103). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62458645200 ops=31417829 p=12 *)
Lemma bsim_025_02 : halts (TM_from_str "1RB1RC_1LC0RA_0RA0LD_1LE0LA_1RF0RG_1LA1RE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31417845). vm_cast_no_check (eq_refl (Some true)). Qed.
