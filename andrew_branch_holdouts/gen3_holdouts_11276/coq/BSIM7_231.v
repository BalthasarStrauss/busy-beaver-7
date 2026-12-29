(* BSIM7_231.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51527501619 ops=807212 p=12 *)
Lemma bsim_231_00 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1LG_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527501623 ops=807212 p=12 *)
Lemma bsim_231_01 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1LG_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527501633 ops=807212 p=12 *)
Lemma bsim_231_02 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.
