(* BSIM7_571.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62654448610 ops=1196422 p=12 *)
Lemma bsim_571_00 : halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1LA1RB_1RB1LF_1LC0RB_0LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1196438). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211759736879 ops=1203125 p=12 *)
Lemma bsim_571_01 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_0LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1203141). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211759736885 ops=1203125 p=12 *)
Lemma bsim_571_02 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1203141). vm_cast_no_check (eq_refl (Some true)). Qed.
