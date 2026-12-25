(* BSIM7_392.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=276976672997 ops=57521832 p=12 *)
Lemma bsim_392_00 : halts (TM_from_str "1RB1RE_0LC1RD_1LA1LC_1RG1RA_1LB1LF_0RA0LE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57521848). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=316079457389 ops=65001359 p=12 *)
Lemma bsim_392_01 : halts (TM_from_str "1RB1LF_1RC0RD_0LD0LE_1RE1LD_---1RF_1RG0LA_1RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65001375). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=195686831160 ops=73817652 p=12 *)
Lemma bsim_392_02 : halts (TM_from_str "1RB1LG_1RC1RA_1LD1RE_1LB1LD_0RB1RF_---1LA_0LD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73817668). vm_cast_no_check (eq_refl (Some true)). Qed.
