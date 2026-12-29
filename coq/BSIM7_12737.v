(* BSIM7_12737.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=844425148243884 ops=35218818 p=12 *)
Lemma bsim_12737_00 : halts (TM_from_str "1RB0LG_1RC0LB_1LD---_0RF1RE_1LG1RD_1LE0RB_0RG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35218834). vm_cast_no_check (eq_refl (Some true)). Qed.
