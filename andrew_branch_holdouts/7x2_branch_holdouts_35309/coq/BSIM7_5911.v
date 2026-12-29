(* BSIM7_5911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019824192 ops=88784010 p=9 *)
Lemma bsim_5911_00 : halts (TM_from_str "1RB---_1LC0LF_0LA1RD_1RE1RD_1LB0RC_1RC0LG_1RE1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88784026). vm_cast_no_check (eq_refl (Some true)). Qed.
