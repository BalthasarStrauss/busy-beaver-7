(* BSIM7_384.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90717706800 ops=49833435 p=12 *)
Lemma bsim_384_00 : halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1LA1LD_1RF1LA_1RG0RC_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49833451). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=191812092511 ops=56021404 p=12 *)
Lemma bsim_384_01 : halts (TM_from_str "1RB---_0RC1RE_1LD1RA_1LB1LC_0RG1LF_1RG0LE_0LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56021420). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=194727324362 ops=56391253 p=12 *)
Lemma bsim_384_02 : halts (TM_from_str "1RB0LF_1LC0LD_1RD1LB_0RE1RD_1RF1RB_1LA0LG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56391269). vm_cast_no_check (eq_refl (Some true)). Qed.
