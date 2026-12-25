(* BSIM7_237.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89436492806665 ops=38824652 p=12 *)
Lemma bsim_237_00 : halts (TM_from_str "1RB0LC_1RC1RB_1LD0RB_---1LE_1LG0LF_0LB1LA_1LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38824668). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=120269452956806 ops=52465959 p=12 *)
Lemma bsim_237_01 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LD_0LE0RA_0LF1LC_1RA1LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52465975). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1431324931697 ops=68730346 p=12 *)
Lemma bsim_237_02 : halts (TM_from_str "1RB---_1LC1LC_1LF0LD_0RE0RG_0LB1RA_1RD1RF_1LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68730362). vm_cast_no_check (eq_refl (Some true)). Qed.
