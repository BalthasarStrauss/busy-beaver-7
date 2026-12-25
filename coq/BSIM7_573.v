(* BSIM7_573.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125609028562 ops=48031713 p=12 *)
Lemma bsim_573_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RF_1LE1LD_0LA1LB_0RB0RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48031729). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125609023004 ops=48031713 p=12 *)
Lemma bsim_573_01 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RF_1LE1LD_0LA1LF_0RB0RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48031729). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83746935128 ops=48032199 p=12 *)
Lemma bsim_573_02 : halts (TM_from_str "1RB0LE_1RC1LF_1RD1RB_1LA1RF_1LB1LE_0RG0LB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48032215). vm_cast_no_check (eq_refl (Some true)). Qed.
