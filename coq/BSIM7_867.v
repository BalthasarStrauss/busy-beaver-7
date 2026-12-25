(* BSIM7_867.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50299482727 ops=22752331 p=12 *)
Lemma bsim_867_00 : halts (TM_from_str "1RB0LC_1LA1RB_1LD1LE_0LB0LG_1RF0RB_---1RE_1RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22752347). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21140825116544 ops=22758071 p=12 *)
Lemma bsim_867_01 : halts (TM_from_str "1RB0RA_0RC1RA_1LD1LF_1LE0LG_1RE0LC_0RB0LF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22758087). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50846343942828 ops=22782381 p=9 *)
Lemma bsim_867_02 : halts (TM_from_str "1RB0RB_1LC0RA_0LD1LC_1LA0LE_1LC1LF_1LC1LG_1LB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22782397). vm_cast_no_check (eq_refl (Some true)). Qed.
