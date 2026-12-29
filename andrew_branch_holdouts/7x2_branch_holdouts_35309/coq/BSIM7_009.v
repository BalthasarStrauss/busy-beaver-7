(* BSIM7_009.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11738561558 ops=256246 p=12 *)
Lemma bsim_009_00 : halts (TM_from_str "1RB1RF_1RC0LB_1LD1RE_1RA1LB_0LG0RD_1RG0LE_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 256262). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11738561565 ops=256248 p=12 *)
Lemma bsim_009_01 : halts (TM_from_str "1RB1RF_1RC0LB_1LD1RE_1RA1LB_0LG0RD_0RF0LE_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 256264). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10560680084 ops=260865 p=12 *)
Lemma bsim_009_02 : halts (TM_from_str "1RB0RA_1RC---_1LD1LC_1RE0LC_1RA0LF_1RD1RG_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 260881). vm_cast_no_check (eq_refl (Some true)). Qed.
