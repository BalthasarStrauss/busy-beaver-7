(* BSIM7_922.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14763111834659 ops=23962077 p=12 *)
Lemma bsim_922_00 : halts (TM_from_str "1RB0LA_1RC0LG_1LD1RE_1LA1LA_---0RF_0RG1RG_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23962093). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58408710966124 ops=23964556 p=12 *)
Lemma bsim_922_01 : halts (TM_from_str "1RB---_0LC0LF_1RF1LD_1LE1RF_1LB0LG_0RD0RF_0LB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23964572). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30980243016 ops=24227667 p=9 *)
Lemma bsim_922_02 : halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1LG0RE_1RF1LC_0RD0RF_0LB1LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24227683). vm_cast_no_check (eq_refl (Some true)). Qed.
