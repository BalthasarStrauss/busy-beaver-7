(* BSIM7_4401.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20541026010 ops=51762983 p=4 *)
Lemma bsim_4401_00 : halts (TM_from_str "1RB0RF_0LC0LF_1RD1LB_0RE0RD_0RF0RC_1LG---_0LA1LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 51762999). vm_cast_no_check (eq_refl (Some true)). Qed.
