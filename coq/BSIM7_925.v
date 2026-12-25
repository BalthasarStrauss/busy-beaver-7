(* BSIM7_925.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6514929805645 ops=24626743 p=10 *)
Lemma bsim_925_00 : halts (TM_from_str "1RB1LD_1RC1RF_0LA1RE_1LA1LC_---0RB_0RG1RA_1RD1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24626759). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301606811501 ops=24826835 p=12 *)
Lemma bsim_925_01 : halts (TM_from_str "1RB0RG_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LG---_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301549491083 ops=24826835 p=12 *)
Lemma bsim_925_02 : halts (TM_from_str "1RB1LC_1RC0LF_0RD0LD_1RE0RA_1LB1RG_1LB0LE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
