(* BSIM7_574.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 574) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10339206580 ops=1216785 p=4 *)
Lemma bsim_574_00 : halts (TM_from_str "1RB0LG_1LC0RA_1LE0LD_1LC0RE_1RD1LF_0RB0LG_1LD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1216801). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10339206580 ops=1216785 p=4 *)
Lemma bsim_574_01 : halts (TM_from_str "1RB1LD_1LC0RA_1LA0LB_0RE0LG_1LC0RF_1RE0LG_1LB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1216801). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=77618654984 ops=1227754 p=12 *)
Lemma bsim_574_02 : halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_1RE0RD_0LB0LF_---0RC_0LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1227770). vm_cast_no_check (eq_refl (Some true)). Qed.
