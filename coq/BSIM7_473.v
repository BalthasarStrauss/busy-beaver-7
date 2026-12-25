(* BSIM7_473.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 473) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1140500667065 ops=46508879 p=12 *)
Lemma bsim_473_00 : halts (TM_from_str "1RB1LD_1LC1LF_1RA0LB_0LC1LE_0RF0LG_0LA0RD_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46508895). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=3439316031496 ops=48258860 p=12 *)
Lemma bsim_473_01 : halts (TM_from_str "1RB0RF_1LC---_1LE0LD_1LE1RD_1RA1LC_0RG0LB_0RE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48258876). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=427203329970 ops=48613840 p=12 *)
Lemma bsim_473_02 : halts (TM_from_str "1RB1LF_1LC1RC_0LE0RD_1RE0RD_1LA0RD_0LG---_0LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48613856). vm_cast_no_check (eq_refl (Some true)). Qed.
