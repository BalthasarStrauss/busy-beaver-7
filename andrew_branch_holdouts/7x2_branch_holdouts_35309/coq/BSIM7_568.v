(* BSIM7_568.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=402461196416 ops=1165453 p=12 *)
Lemma bsim_568_00 : halts (TM_from_str "1RB---_1RC1RA_0RD1RE_0LE0RF_1LD0LG_0RE0RD_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1165469). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=246217064531 ops=1173761 p=12 *)
Lemma bsim_568_01 : halts (TM_from_str "1RB1RF_1RC0LB_1LD1RE_1RA1LB_0LG0RD_0RE0LE_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1173777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12277137256 ops=1178488 p=12 *)
Lemma bsim_568_02 : halts (TM_from_str "1RB0LF_1LC0RA_0LE0LD_1LC1LB_0LF1LA_1RG0RF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1178504). vm_cast_no_check (eq_refl (Some true)). Qed.
