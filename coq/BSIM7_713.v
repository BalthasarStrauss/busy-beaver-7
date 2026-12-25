(* BSIM7_713.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 713) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108362319469307 ops=35899151 p=12 *)
Lemma bsim_713_00 : halts (TM_from_str "1RB0LB_0RC1RE_1LD1LC_0RE1LF_---1RF_1RG0RA_1LC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35899167). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=168563479247710 ops=35899155 p=12 *)
Lemma bsim_713_01 : halts (TM_from_str "1RB1LB_0RC0LD_1LB1RD_1RE1LE_1LF1RG_0LB0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35899171). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=68032577677828 ops=36027348 p=12 *)
Lemma bsim_713_02 : ~ halts (TM_from_str "1RB0RD_0RC0RA_0LD1RF_1LE0LE_1RA0LC_1LF0RG_---1LD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 36027364). vm_cast_no_check (eq_refl (Some false)). Qed.
