(* BSIM7_748.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123126945393 ops=1507571 p=12 *)
Lemma bsim_748_00 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1RE_0LA0LC_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123126945397 ops=1507571 p=12 *)
Lemma bsim_748_01 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1RE_0LA0RE_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123126945395 ops=1507571 p=12 *)
Lemma bsim_748_02 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1RE_0LA1RB_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.
