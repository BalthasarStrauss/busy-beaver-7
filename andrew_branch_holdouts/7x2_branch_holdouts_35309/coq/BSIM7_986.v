(* BSIM7_986.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203905604769 ops=1940255 p=12 *)
Lemma bsim_986_00 : halts (TM_from_str "1RB1LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940271). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152930543256 ops=1940262 p=12 *)
Lemma bsim_986_01 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA0LG_1RF0RE_1LA0RB_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940278). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152930543252 ops=1940262 p=12 *)
Lemma bsim_986_02 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA0LG_1RF0RE_1LA0RB_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940278). vm_cast_no_check (eq_refl (Some true)). Qed.
