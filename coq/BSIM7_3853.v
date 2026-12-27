(* BSIM7_3853.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3853) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46816747957109 ops=30284885 p=12 *)
Lemma bsim_3853_00 : halts (TM_from_str "1RB0LA_1RC1RD_0LD0RE_1RF1LA_0RB1RG_1LB1RE_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30284901). vm_cast_no_check (eq_refl (Some true)). Qed.
