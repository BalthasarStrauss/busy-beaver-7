(* BSIM7_202.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572256162784 ops=47496736 p=12 *)
Lemma bsim_202_00 : halts (TM_from_str "1RB0LC_1RC1RA_1LD0RG_0RB0RE_0RC1LF_0LE0LF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47496752). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=268727255222 ops=73448765 p=12 *)
Lemma bsim_202_01 : halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1LA1LE_1LD0RG_0RD---_0RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73448781). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=311769003030 ops=94217898 p=12 *)
Lemma bsim_202_02 : halts (TM_from_str "1RB1RD_1LC1RF_1RE1LD_0LC0LE_1RB0RC_1RG0RC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 94217914). vm_cast_no_check (eq_refl (Some true)). Qed.
