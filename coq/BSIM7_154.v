(* BSIM7_154.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129464295698 ops=44570914 p=12 *)
Lemma bsim_154_00 : halts (TM_from_str "1RB0RF_1RC1RG_0LD0RD_1RA1LE_0LC1LE_1LF1LE_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44570930). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=198239875369686 ops=52463583 p=9 *)
Lemma bsim_154_01 : halts (TM_from_str "1RB1RD_1LC1RG_1RA1LB_0RF0LE_0RC0LA_1RE1LF_---0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 52463599). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54136216108 ops=65294182 p=12 *)
Lemma bsim_154_02 : halts (TM_from_str "1RB0RA_0LC0RF_1LE0RD_0LE1RG_1RC0LB_1RA1LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65294198). vm_cast_no_check (eq_refl (Some true)). Qed.
