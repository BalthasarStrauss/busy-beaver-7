(* BSIM7_9324.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9324) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=258646901195 ops=41771326 p=5 *)
Lemma bsim_9324_00 : halts (TM_from_str "1RB1LF_0LC0LB_1RE1RD_1LB---_0RF0RB_1RG1RF_0RA0RC") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 41771342). vm_cast_no_check (eq_refl (Some true)). Qed.
