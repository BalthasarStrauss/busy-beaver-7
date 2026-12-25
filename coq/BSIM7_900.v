(* BSIM7_900.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 900) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821398375075 ops=39125534 p=8 *)
Lemma bsim_900_00 : halts (TM_from_str "1RB1LG_0LC1LD_1LA0RD_1LB1RE_1LF1RE_---1RC_1LE0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39125550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42968608240640 ops=39125534 p=8 *)
Lemma bsim_900_01 : halts (TM_from_str "1RB1LG_1LC1RE_0LF0LD_1LA1RB_0RB1LD_---1RB_1LF0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39125550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152855785628836 ops=39458458 p=12 *)
Lemma bsim_900_02 : halts (TM_from_str "1RB0LE_1RC0RB_1LD0RB_1LA0LC_1LF1LG_1RD1LC_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39458474). vm_cast_no_check (eq_refl (Some true)). Qed.
