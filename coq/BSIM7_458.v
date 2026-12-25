(* BSIM7_458.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=567354651131926 ops=70638264 p=12 *)
Lemma bsim_458_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LD0RF_1LA0LD_1LB---_1RG1LB_0RC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70638280). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=111748852078139 ops=71989436 p=12 *)
Lemma bsim_458_01 : halts (TM_from_str "1RB0LC_0RC1RE_0LD1LD_1LA0RG_1RF---_1RD1RC_0RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71989452). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203882424297 ops=74687902 p=12 *)
Lemma bsim_458_02 : halts (TM_from_str "1RB1RA_1RC1LF_0LD1LE_---1LC_1RC1RF_1LG0RE_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74687918). vm_cast_no_check (eq_refl (Some true)). Qed.
