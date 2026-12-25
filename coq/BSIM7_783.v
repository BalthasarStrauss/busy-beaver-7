(* BSIM7_783.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 783) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=326022155086220 ops=42581238 p=12 *)
Lemma bsim_783_00 : halts (TM_from_str "1RB1LG_1RC0LC_1LD1RF_1LB1LE_0LB1LA_1LB0RF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42581254). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101572166019839 ops=42645279 p=12 *)
Lemma bsim_783_01 : halts (TM_from_str "1RB0LE_1LC1LD_1RA0LD_1LB0RG_0LD1RF_0RE0RF_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42645295). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=646512954585601 ops=42664144 p=10 *)
Lemma bsim_783_02 : halts (TM_from_str "1RB1LE_0RC1LB_0RD1RE_1RE0LF_1LD0RB_1LA0LG_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42664160). vm_cast_no_check (eq_refl (Some true)). Qed.
