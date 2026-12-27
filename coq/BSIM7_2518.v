(* BSIM7_2518.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2518) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51545914053 ops=34624300 p=11 *)
Lemma bsim_2518_00 : halts (TM_from_str "1RB---_1RC1LD_0LB1RE_1LF1LB_1RG0RC_0RG1RF_1LC1LA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 34624316). vm_cast_no_check (eq_refl (Some true)). Qed.
