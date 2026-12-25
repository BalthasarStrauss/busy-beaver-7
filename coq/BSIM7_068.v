(* BSIM7_068.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 68) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=244668464947 ops=64638493 p=12 *)
Lemma bsim_068_00 : halts (TM_from_str "1RB1LF_0LC0RG_1LD0RD_1RE1LB_1LA1RA_1LE0RC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 64638509). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=316079457389 ops=65001359 p=12 *)
Lemma bsim_068_01 : halts (TM_from_str "1RB1LB_1RC0RD_0LD0LE_1RE1LD_---1RF_1RA0LG_1RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65001375). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=350548761367 ops=65201625 p=12 *)
Lemma bsim_068_02 : halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_1LB0LG_0LB1RF_1LA1RB_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65201641). vm_cast_no_check (eq_refl (Some true)). Qed.
