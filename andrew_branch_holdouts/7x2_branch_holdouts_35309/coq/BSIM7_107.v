(* BSIM7_107.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 107) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16151883946 ops=433833 p=4 *)
Lemma bsim_107_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RG_0RF---_0LG0LD_1RA0RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 433849). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16151883943 ops=433833 p=4 *)
Lemma bsim_107_01 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RG_0RF---_0LG0LD_1RA0RC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 433849). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16153254056 ops=433848 p=4 *)
Lemma bsim_107_02 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RG_0RF---_0LG0LD_1RA1RD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 433864). vm_cast_no_check (eq_refl (Some true)). Qed.
