(* BSIM7_174.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37606177879396 ops=21525630 p=10 *)
Lemma bsim_174_00 : halts (TM_from_str "1RB1LG_1RC0RB_0RD1RB_1RE---_1LF0RA_1LD1LE_0LA1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21525646). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211106341588019 ops=39135978 p=9 *)
Lemma bsim_174_01 : halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1RE0RA_0LF1RG_1LA1LF_0RA1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 39135994). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=84098568768852 ops=41727430 p=12 *)
Lemma bsim_174_02 : halts (TM_from_str "1RB---_1LC1RE_1RB1LD_1LC0LC_1RA1RF_1RD0RG_1RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41727446). vm_cast_no_check (eq_refl (Some true)). Qed.
