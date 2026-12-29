(* BSIM7_989.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 989) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152930543251 ops=1940267 p=12 *)
Lemma bsim_989_00 : halts (TM_from_str "1RB---_1LC1RA_1LE1RD_0RF0RB_1LF0LE_1RC0LG_1RD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940283). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152930543251 ops=1940267 p=12 *)
Lemma bsim_989_01 : halts (TM_from_str "1RB---_1LC1RA_1LE1RD_0RG0RB_1RD0LF_1LG0LF_1RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940283). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152931367651 ops=1941879 p=12 *)
Lemma bsim_989_02 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1LG_0LB0RC_0LE0LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1941895). vm_cast_no_check (eq_refl (Some true)). Qed.
