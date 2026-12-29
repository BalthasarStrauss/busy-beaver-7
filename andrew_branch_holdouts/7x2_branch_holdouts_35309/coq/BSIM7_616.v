(* BSIM7_616.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 616) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123124543046 ops=1507559 p=12 *)
Lemma bsim_616_00 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1RE_1LA0LC_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507575). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123124543048 ops=1507559 p=12 *)
Lemma bsim_616_01 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1RE_1LA1RB_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507575). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123124543062 ops=1507559 p=12 *)
Lemma bsim_616_02 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1RE_1LA1RD_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507575). vm_cast_no_check (eq_refl (Some true)). Qed.
