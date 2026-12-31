(* BSIM7_17368.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17368) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907566623618 ops=24333864 p=4 *)
Lemma bsim_17368_00 : halts (TM_from_str "1RB---_1LC0RF_1LE0RD_1LC1RC_1LG0LF_1LB1RD_0RG1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24333880). vm_cast_no_check (eq_refl (Some true)). Qed.
