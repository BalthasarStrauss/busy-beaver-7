(* BSIM7_9494.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13027970477139 ops=42580491 p=10 *)
Lemma bsim_9494_00 : halts (TM_from_str "1RB0LB_1LC1LB_1RD0LB_0RF0RE_0RC1RG_1LA---_0RA0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42580507). vm_cast_no_check (eq_refl (Some true)). Qed.
