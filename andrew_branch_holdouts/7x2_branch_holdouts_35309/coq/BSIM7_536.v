(* BSIM7_536.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 536) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139813207075 ops=1084169 p=12 *)
Lemma bsim_536_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LC0RA_0RF1LA_1LG1RD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084185). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108744932876 ops=1084170 p=12 *)
Lemma bsim_536_01 : halts (TM_from_str "1RB1LD_1LC---_0LA0RA_1RE0LE_1LF0RE_0LG1LB_0RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084186). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108744250238 ops=1084170 p=12 *)
Lemma bsim_536_02 : halts (TM_from_str "1RB1LG_0RC---_1LD0RC_0LE0LB_0RG1LF_0LA0RA_1RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084186). vm_cast_no_check (eq_refl (Some true)). Qed.
