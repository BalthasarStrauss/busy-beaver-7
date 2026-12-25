(* BSIM7_952.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43389150718 ops=21080065 p=12 *)
Lemma bsim_952_00 : halts (TM_from_str "1RB0LE_1RC0LA_0LD0RG_1LB1RD_1RE1RF_1LA0RD_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21080081). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26497044940620 ops=21349851 p=12 *)
Lemma bsim_952_01 : halts (TM_from_str "1RB1RG_1RC1LF_1RD1RA_1LE1RA_---0LB_0LE1LB_0RC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21349867). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=138362743785328 ops=21422274 p=8 *)
Lemma bsim_952_02 : halts (TM_from_str "1RB0LD_1RC1LC_1RD1RG_1RE0RA_0LF---_0LA1LF_0RG1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21422290). vm_cast_no_check (eq_refl (Some true)). Qed.
