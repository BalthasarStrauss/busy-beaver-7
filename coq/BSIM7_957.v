(* BSIM7_957.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7107857517619 ops=22600836 p=12 *)
Lemma bsim_957_00 : halts (TM_from_str "1RB1LC_1LA1RE_0LD1LF_1LB1LG_1RA0RB_1LC1LA_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22600852). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57941166848 ops=22705799 p=12 *)
Lemma bsim_957_01 : halts (TM_from_str "1RB1RE_1LC1LG_1RD0LB_0RA1RD_1LF0LD_1LB1LE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22705815). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52776688171311 ops=22730721 p=10 *)
Lemma bsim_957_02 : halts (TM_from_str "1RB1LD_0RC1RD_1LD---_0LE0LE_1LF0LD_1RG1RA_0RE0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730737). vm_cast_no_check (eq_refl (Some true)). Qed.
