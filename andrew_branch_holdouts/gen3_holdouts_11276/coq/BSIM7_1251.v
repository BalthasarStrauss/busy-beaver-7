(* BSIM7_1251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019824192 ops=88784010 p=9 *)
Lemma bsim_1251_00 : halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_1RA0LF_1RE0LG_1RD1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88784026). vm_cast_no_check (eq_refl (Some true)). Qed.
