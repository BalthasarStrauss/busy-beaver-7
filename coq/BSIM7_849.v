(* BSIM7_849.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65683736154 ops=46565195 p=9 *)
Lemma bsim_849_00 : halts (TM_from_str "1RB1RF_1LC1RE_1LA0LD_0LE0LF_1RA0RA_1RE0LG_---1LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46565211). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=377512613079178 ops=46601197 p=10 *)
Lemma bsim_849_01 : halts (TM_from_str "1RB0RA_0LC1RC_---1LD_1LE1RA_0LF1LG_1RG0LA_0RD0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46601213). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=447020799765333 ops=46615645 p=12 *)
Lemma bsim_849_02 : halts (TM_from_str "1RB1LF_1LC1RA_1LA0LD_0LE0LF_0RF1LG_0LC0RB_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46615661). vm_cast_no_check (eq_refl (Some true)). Qed.
