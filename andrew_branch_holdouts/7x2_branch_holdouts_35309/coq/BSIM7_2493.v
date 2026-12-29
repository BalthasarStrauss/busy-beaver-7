(* BSIM7_2493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15906569338326 ops=17141431 p=12 *)
Lemma bsim_2493_00 : halts (TM_from_str "1RB1RG_1RC0RG_0RD0RB_1RE0LB_1LF1RC_0LA0LF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17141447). vm_cast_no_check (eq_refl (Some true)). Qed.
