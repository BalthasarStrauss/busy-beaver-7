(* BSIM7_687.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 687) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69950077189 ops=26907099 p=11 *)
Lemma bsim_687_00 : halts (TM_from_str "1RB1LA_1RC0RE_1LD1LE_1LG0LA_1RF0RD_---0RD_0LD1RF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 26907115). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=9735468105030 ops=27083432 p=12 *)
Lemma bsim_687_01 : halts (TM_from_str "1RB0LD_0RC0LE_1RD0RF_1LA1RG_0LF1RE_1RA0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301591525496 ops=27083432 p=12 *)
Lemma bsim_687_02 : halts (TM_from_str "1RB0LE_0RC0LC_1RD0RF_1LA1RG_1LA0LE_1RA0RE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
