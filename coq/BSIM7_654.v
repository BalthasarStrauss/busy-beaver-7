(* BSIM7_654.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 654) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41700319914334 ops=28231151 p=12 *)
Lemma bsim_654_00 : halts (TM_from_str "1RB1LE_1RC0RC_0RD0RC_1LE1LA_0LF0LG_0LB1LA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28231167). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=84854844398 ops=28418178 p=6 *)
Lemma bsim_654_01 : halts (TM_from_str "1RB1RF_1LC1RA_0LB0LD_1LE0LD_1RA0RF_0RE0RG_0LC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 28418194). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=129085028029449 ops=28542772 p=12 *)
Lemma bsim_654_02 : halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_0LE0RA_1LF1RE_---1LG_1RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28542788). vm_cast_no_check (eq_refl (Some true)). Qed.
