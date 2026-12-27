(* BSIM7_7929.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7929) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44954007953297 ops=34213907 p=10 *)
Lemma bsim_7929_00 : halts (TM_from_str "1RB1LB_1RC0LB_1LA1RD_0RA0RE_0RF0RA_0RG1LG_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34213923). vm_cast_no_check (eq_refl (Some true)). Qed.
