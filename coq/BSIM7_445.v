(* BSIM7_445.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11060708706595 ops=20008955 p=9 *)
Lemma bsim_445_00 : halts (TM_from_str "1RB0LB_0LC0RF_0RA1LD_1LE1LA_0LC0RC_1RG1RC_---1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20008971). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14535460618860 ops=22135641 p=9 *)
Lemma bsim_445_01 : halts (TM_from_str "1RB1RF_1RC0LC_1LD1RE_1LB0LD_0RA0RG_1LG---_1LB0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=134730858688100 ops=22525596 p=12 *)
Lemma bsim_445_02 : halts (TM_from_str "1RB1RC_0LA0RB_1LD---_1LE1LD_0LF1LG_0RG1LF_1RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525612). vm_cast_no_check (eq_refl (Some true)). Qed.
