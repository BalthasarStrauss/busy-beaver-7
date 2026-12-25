(* BSIM7_899.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 899) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5027077771256 ops=37955591 p=10 *)
Lemma bsim_899_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_0RF0LE_1RC0LG_0RG---_0LC0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37955607). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=185272023388 ops=38296699 p=12 *)
Lemma bsim_899_01 : halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE1RF_0LC1LE_---0RG_0RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38296715). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=295361312248898 ops=38740883 p=12 *)
Lemma bsim_899_02 : halts (TM_from_str "1RB0RF_1LC1RG_1LB1RD_1RF0LE_1LD1LE_0RA0LC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38740899). vm_cast_no_check (eq_refl (Some true)). Qed.
