(* BSIM7_815.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122444121013 ops=31373278 p=8 *)
Lemma bsim_815_00 : halts (TM_from_str "1RB1RB_1LC0RE_1RA0LD_0LE1LB_1LF0RG_0LG---_1LC1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31373294). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=109218586832749 ops=31431120 p=10 *)
Lemma bsim_815_01 : halts (TM_from_str "1RB0LA_1RC1RG_0RD0LA_1LE0RF_1LA0RC_1RB1RC_---1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31431136). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52948504744723 ops=31844103 p=12 *)
Lemma bsim_815_02 : halts (TM_from_str "1RB---_0LC1RD_1LD1RC_1RF0LE_1LB0LC_0RG1RA_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31844119). vm_cast_no_check (eq_refl (Some true)). Qed.
