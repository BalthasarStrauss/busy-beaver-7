(* BSIM7_098.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 98) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38110196846 ops=20780081 p=12 *)
Lemma bsim_098_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0LF_0RF0RB_1RC0RB_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20780097). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=48829995223058 ops=23365829 p=12 *)
Lemma bsim_098_01 : halts (TM_from_str "1RB0LE_1RC0RF_1LD0RE_1LB0LD_1RA0RG_1RC0LE_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23365845). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=154580834699655 ops=27531632 p=12 *)
Lemma bsim_098_02 : halts (TM_from_str "1RB1LF_1RC0RA_0LD1LC_0LB1LE_1RB0LA_0RG---_0LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27531648). vm_cast_no_check (eq_refl (Some true)). Qed.
