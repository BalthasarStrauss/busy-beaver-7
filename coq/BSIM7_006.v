(* BSIM7_006.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17481914520795 ops=22258979 p=7 *)
Lemma bsim_006_00 : halts (TM_from_str "1RB---_1LC0RE_1RA1LD_0LC1RG_0RG1RF_0RD1RA_1RB0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22258995). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39220140017 ops=22292969 p=12 *)
Lemma bsim_006_01 : halts (TM_from_str "1RB1RD_1LC1RE_0LD1LC_1RA1LE_0RG0LF_0RC1LA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22292985). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26854208782 ops=22437285 p=12 *)
Lemma bsim_006_02 : halts (TM_from_str "1RB0LG_1LC0LF_0LB1LD_1RE0LA_0RC0RE_0LD---_0RD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22437301). vm_cast_no_check (eq_refl (Some true)). Qed.
