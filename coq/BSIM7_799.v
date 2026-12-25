(* BSIM7_799.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284565293818 ops=23918800 p=6 *)
Lemma bsim_799_00 : halts (TM_from_str "1RB0RG_1LC0RE_0LD0LB_1RE0LB_1RF0RA_0LE0RD_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23918816). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=24339176836423 ops=24217311 p=8 *)
Lemma bsim_799_01 : halts (TM_from_str "1RB0LF_1RC1RF_1LD1RB_1LE0LD_1RE0RA_0LE1RG_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24217327). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54220968148 ops=24248443 p=12 *)
Lemma bsim_799_02 : halts (TM_from_str "1RB0RE_1LC1RA_1RF0LD_1RA1RB_0RG1RF_1LG1RF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24248459). vm_cast_no_check (eq_refl (Some true)). Qed.
