(* BSIM7_301.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=227204151819116 ops=40038581 p=12 *)
Lemma bsim_301_00 : halts (TM_from_str "1RB0RE_1RC1RA_1LD0RE_1LF1LA_1RA0LD_1LG0LD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40038597). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=305177027943944 ops=42199267 p=12 *)
Lemma bsim_301_01 : halts (TM_from_str "1RB1LA_1LC0RB_1LE0LD_0RC---_1LF1LE_0LG1RA_0RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42199283). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35266611390804 ops=42571491 p=12 *)
Lemma bsim_301_02 : halts (TM_from_str "1RB0RE_0LC1LE_---1LD_1LA1LF_1RF1RA_0LD1LG_0LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42571507). vm_cast_no_check (eq_refl (Some true)). Qed.
