(* BSIM7_667.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 667) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=221090232332792 ops=33605831 p=12 *)
Lemma bsim_667_00 : halts (TM_from_str "1RB0RG_0RC1RA_1LD0RF_0RD1LE_0LF0RB_1RA1LD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605847). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=73696769873501 ops=33605835 p=12 *)
Lemma bsim_667_01 : halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_0LB1LC_0RC0RG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605851). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=97123708216637 ops=33651470 p=6 *)
Lemma bsim_667_02 : halts (TM_from_str "1RB0LB_1LC0RB_0RG1LD_0LE---_1LF1RG_1LG0RC_1LA1RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 33651486). vm_cast_no_check (eq_refl (Some true)). Qed.
