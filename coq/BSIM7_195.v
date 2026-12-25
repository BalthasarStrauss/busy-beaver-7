(* BSIM7_195.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28787898054291 ops=20625772 p=12 *)
Lemma bsim_195_00 : halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_1RE1LE_1LF---_0LC0LB_1LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20625788). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=3149174578129 ops=20839221 p=12 *)
Lemma bsim_195_01 : halts (TM_from_str "1RB0RB_0LC0RA_1LE1LD_1LC0LG_0LF1LB_1LA1LC_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20839237). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57736425885 ops=24623160 p=12 *)
Lemma bsim_195_02 : halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1LG_---0RF_1RD0RA_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24623176). vm_cast_no_check (eq_refl (Some true)). Qed.
