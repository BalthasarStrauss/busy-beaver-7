(* BSIM7_1893.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1893) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3574305978151 ops=7267366 p=12 *)
Lemma bsim_1893_00 : halts (TM_from_str "1RB0RC_1LA0LD_1LG1LB_0LA1LE_1RF1LB_0RD0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7267382). vm_cast_no_check (eq_refl (Some true)). Qed.
