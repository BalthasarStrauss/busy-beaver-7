(* BSIM7_518.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 518) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129986431878 ops=995853 p=12 *)
Lemma bsim_518_00 : halts (TM_from_str "1RB1RD_1RC0LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 995869). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=129986431948 ops=995857 p=12 *)
Lemma bsim_518_01 : halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 995873). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=40914680594 ops=996758 p=12 *)
Lemma bsim_518_02 : halts (TM_from_str "1RB---_1LC0RB_0LF1LD_1LE0LE_1LB0LC_1RA0LG_0LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 996774). vm_cast_no_check (eq_refl (Some true)). Qed.
