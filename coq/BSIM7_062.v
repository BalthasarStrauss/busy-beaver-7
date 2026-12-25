(* BSIM7_062.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 62) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=251553239920708 ops=57994191 p=12 *)
Lemma bsim_062_00 : halts (TM_from_str "1RB0LA_1RC0RF_1LD0RD_---1LE_1RA1LA_1RG1LA_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57994207). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=204803904644519 ops=58037469 p=12 *)
Lemma bsim_062_01 : halts (TM_from_str "1RB1RA_1RC1RE_0RD---_1LC1LA_1RF0RA_1LG0LG_0LB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58037485). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=198633125608 ops=58305599 p=12 *)
Lemma bsim_062_02 : halts (TM_from_str "1RB1RF_0LC1RD_1LD1LB_1LA0LE_---0RD_1LG0RA_0LB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58305615). vm_cast_no_check (eq_refl (Some true)). Qed.
