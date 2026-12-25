(* BSIM7_958.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 958) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76556801877 ops=22737380 p=12 *)
Lemma bsim_958_00 : halts (TM_from_str "1RB1RC_1LC0LE_1RD1LB_---0RA_1RF1RG_0LC1RC_0RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22737396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=9232858488631 ops=22810708 p=12 *)
Lemma bsim_958_01 : halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1RA0LB_1LA1LF_0LG0RA_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22810724). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29571821034 ops=22913233 p=12 *)
Lemma bsim_958_02 : halts (TM_from_str "1RB1RE_0LC1RC_---1RD_1LA0LF_1LF0RE_1LD0LG_0LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22913249). vm_cast_no_check (eq_refl (Some true)). Qed.
