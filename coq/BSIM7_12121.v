(* BSIM7_12121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39414291867663 ops=24775102 p=12 *)
Lemma bsim_12121_00 : halts (TM_from_str "1RB0LE_1LC0LF_1RD0RC_1LA0RC_1LB---_1LG1RE_1RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24775118). vm_cast_no_check (eq_refl (Some true)). Qed.
