(* BSIM7_613.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 613) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=166170075571 ops=63634576 p=12 *)
Lemma bsim_613_00 : halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_1LC0LE_0RB0RC_1LD1LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63634592). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=499933690774 ops=64051134 p=12 *)
Lemma bsim_613_01 : ~ halts (TM_from_str "1RB1LB_1LC1RE_---0LD_1LA1LF_1RB1RG_0RF0LE_0RE0RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 64051150). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=271155733887 ops=64272183 p=12 *)
Lemma bsim_613_02 : halts (TM_from_str "1RB1LC_1LC0RE_1LA0LD_1LC1LE_0RF1RE_---1RG_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 64272199). vm_cast_no_check (eq_refl (Some true)). Qed.
