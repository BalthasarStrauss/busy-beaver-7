(* BSIM7_686.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63783693243621 ops=26143062 p=7 *)
Lemma bsim_686_00 : halts (TM_from_str "1RB0LA_0LC1RD_1LB1LA_0RE---_1RF1RE_0RC0RG_0LB0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26143078). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33891309119938 ops=26154522 p=12 *)
Lemma bsim_686_01 : halts (TM_from_str "1RB1RC_1RC1RG_0RD1LD_1LE0RA_1LF---_1RF0LG_0LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26154538). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=69950095899 ops=26907099 p=11 *)
Lemma bsim_686_02 : halts (TM_from_str "1RB1LA_1RC0RE_1LD1LE_1LG0LA_1RF0RD_---0RD_0LD0RC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 26907115). vm_cast_no_check (eq_refl (Some true)). Qed.
