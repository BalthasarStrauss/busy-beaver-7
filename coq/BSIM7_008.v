(* BSIM7_008.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913945742313 ops=23060615 p=12 *)
Lemma bsim_008_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LG1LE_0LC0LA_---0RA_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23060631). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32260528149920 ops=23185837 p=7 *)
Lemma bsim_008_01 : halts (TM_from_str "1RB0RC_0RC0LG_1LD1RB_1LE0LA_1LF0LD_1LB1LA_---1RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23185853). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36590441615 ops=23227628 p=12 *)
Lemma bsim_008_02 : halts (TM_from_str "1RB0RG_1LC1RA_0LE1RD_0RF1LE_1RA0LF_1LC1RD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
