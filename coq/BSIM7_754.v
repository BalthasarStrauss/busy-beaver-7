(* BSIM7_754.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22346298250171 ops=36106797 p=12 *)
Lemma bsim_754_00 : halts (TM_from_str "1RB1LA_1RC1RG_1RD1LE_1LC1RF_1LC0LC_---0RA_1RF1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36106813). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=88422247227702 ops=36312912 p=12 *)
Lemma bsim_754_01 : halts (TM_from_str "1RB1LA_1RC1RE_1LD0LC_0RB0LC_1RF0RE_0RA1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36312928). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211106274479064 ops=36314605 p=10 *)
Lemma bsim_754_02 : halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LF1RE_0RC---_1LA0LF_0RD0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36314621). vm_cast_no_check (eq_refl (Some true)). Qed.
