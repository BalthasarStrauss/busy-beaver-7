(* BSIM7_575.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77618655012 ops=1227755 p=12 *)
Lemma bsim_575_00 : halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_1RE0RD_0LB0LF_---0RC_0LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1227771). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=77618655036 ops=1227756 p=12 *)
Lemma bsim_575_01 : halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_1RE0RD_0LB0LF_---0RC_0LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1227772). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=77618655044 ops=1227757 p=12 *)
Lemma bsim_575_02 : halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_1RE0RD_0LB0LF_---0RC_0LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1227773). vm_cast_no_check (eq_refl (Some true)). Qed.
