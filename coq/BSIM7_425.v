(* BSIM7_425.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35862891369965 ops=22375576 p=12 *)
Lemma bsim_425_00 : halts (TM_from_str "1RB0RF_1RC1LA_0RD1RA_1RE1RG_1LF0LE_1RA0LE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22375592). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=47411232098 ops=43284417 p=12 *)
Lemma bsim_425_01 : halts (TM_from_str "1RB0LB_1LC1LG_---1LD_1LE1LA_0RF0LE_1RF1RB_1RE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43284433). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=47771811061620 ops=44578974 p=12 *)
Lemma bsim_425_02 : halts (TM_from_str "1RB0LG_0RC0RB_1LD1LA_0LE1RD_1LF0LD_1LB1LC_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44578990). vm_cast_no_check (eq_refl (Some true)). Qed.
