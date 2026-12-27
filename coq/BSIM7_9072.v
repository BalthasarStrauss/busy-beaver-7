(* BSIM7_9072.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9072) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88820922477285 ops=21462951 p=12 *)
Lemma bsim_9072_00 : halts (TM_from_str "1RB0RD_1LC1RC_1LA0RC_0LF0LE_1LD0RG_1LG---_1LB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21462967). vm_cast_no_check (eq_refl (Some true)). Qed.
