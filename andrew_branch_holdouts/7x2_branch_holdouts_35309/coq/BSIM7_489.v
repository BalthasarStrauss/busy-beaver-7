(* BSIM7_489.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 489) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51527501625 ops=867974 p=12 *)
Lemma bsim_489_00 : halts (TM_from_str "1RB---_0LC1LA_0LD0LB_1RE0RD_1LF0RD_1LG0LE_1RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 867990). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527501625 ops=867974 p=12 *)
Lemma bsim_489_01 : halts (TM_from_str "1RB---_0LC1LA_0LD0LB_1RE0RD_1LF0RD_1LG0LE_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 867990). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527501625 ops=867974 p=12 *)
Lemma bsim_489_02 : halts (TM_from_str "1RB---_0LC1RA_0LD0LB_1RE0RD_1LF0RD_1LG0LE_1RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 867990). vm_cast_no_check (eq_refl (Some true)). Qed.
