(* BSIM7_961.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 961) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36596234321 ops=23227628 p=12 *)
Lemma bsim_961_00 : halts (TM_from_str "1RB0LC_1LC0RE_1LE1RD_0RC1LA_0LF1RG_1RA0LB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=48800755553 ops=23227628 p=12 *)
Lemma bsim_961_01 : halts (TM_from_str "1RB1RD_1LC0RE_1RA0LD_1LE1RF_0LC0RG_0RD0LA_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1410467632425 ops=23372618 p=4 *)
Lemma bsim_961_02 : halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_1LE0LE_1RB0LD_1RB1RE_1LB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23372634). vm_cast_no_check (eq_refl (Some true)). Qed.
