(* BSIM7_825.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=31345335458928 ops=37851556 p=8 *)
Lemma bsim_825_00 : ~ halts (TM_from_str "1RB0LE_1RC1RD_0LB0RG_1LE0RF_0LF1LA_1RD1RB_---0RA") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 37851572). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=96322065974155 ops=38010808 p=12 *)
Lemma bsim_825_01 : halts (TM_from_str "1RB1LB_1LC1RF_0LD1LC_1RE0LA_1LF1LA_---0RG_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38010824). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=441021655339749 ops=38017693 p=12 *)
Lemma bsim_825_02 : halts (TM_from_str "1RB0LE_1LC0LA_1RD1LD_1RE0LB_1LF1RE_---0RG_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38017709). vm_cast_no_check (eq_refl (Some true)). Qed.
