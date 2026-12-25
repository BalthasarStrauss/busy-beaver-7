(* BSIM7_532.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188908999 ops=26433871 p=12 *)
Lemma bsim_532_00 : halts (TM_from_str "1RB1LG_0RC1RB_0LD1RF_1LD0LE_1LA---_0RA0LB_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26433887). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54188925526 ops=26434207 p=12 *)
Lemma bsim_532_01 : halts (TM_from_str "1RB1LD_1LC1LF_0RE0LD_1LB---_1RB1RE_0RA0RG_0LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26434223). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54188921448 ops=26450485 p=12 *)
Lemma bsim_532_02 : halts (TM_from_str "1RB1RE_0LC0RE_0LD1LC_0RA1LF_1RA0LG_0LA0RC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26450501). vm_cast_no_check (eq_refl (Some true)). Qed.
