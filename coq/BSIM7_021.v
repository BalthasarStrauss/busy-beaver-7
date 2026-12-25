(* BSIM7_021.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 21) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=4060543939209 ops=28541791 p=12 *)
Lemma bsim_021_00 : ~ halts (TM_from_str "1RB1LB_1RC1LD_0RD0RC_0LE0LF_0LA---_1LF1LG_1LB1RG") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 28541807). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=96108616878951 ops=28834765 p=12 *)
Lemma bsim_021_01 : halts (TM_from_str "1RB0RC_1RC1RA_1LD0RA_0LF0LE_0LC1LE_1LA1LG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28834781). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=87502127603 ops=29028908 p=12 *)
Lemma bsim_021_02 : halts (TM_from_str "1RB1LC_1LA1RD_1LA0LB_0RE1RB_1RF1RC_0LG0RE_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29028924). vm_cast_no_check (eq_refl (Some true)). Qed.
