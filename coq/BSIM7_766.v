(* BSIM7_766.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157081143987207 ops=39345432 p=8 *)
Lemma bsim_766_00 : halts (TM_from_str "1RB1RG_0RC0LE_0RD0LA_1LE1RF_0LF1LE_1LC1RA_0LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39345448). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=210307018624501 ops=39364663 p=10 *)
Lemma bsim_766_01 : halts (TM_from_str "1RB1LD_1RC0LA_1LA0RG_1RF1RE_0LE0LD_1LA0RA_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39364679). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7778392016686 ops=39531277 p=8 *)
Lemma bsim_766_02 : halts (TM_from_str "1RB1LF_1RC1LC_0LD0RE_0LA1LD_1RC0RD_1LG0LB_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39531293). vm_cast_no_check (eq_refl (Some true)). Qed.
