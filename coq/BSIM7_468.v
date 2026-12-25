(* BSIM7_468.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=154171918759146 ops=57946091 p=12 *)
Lemma bsim_468_00 : halts (TM_from_str "1RB1LC_1LC0RE_1RE0LD_1LA0LG_1RB1LF_0RB0LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57946107). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=907201771270758 ops=75855282 p=6 *)
Lemma bsim_468_01 : halts (TM_from_str "1RB0LE_1LC1RG_0RA0LD_0LE0LG_1LF1LC_0RB1RE_0RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 75855298). vm_cast_no_check (eq_refl (Some true)). Qed.
