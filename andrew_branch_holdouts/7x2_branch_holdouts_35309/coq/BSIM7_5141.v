(* BSIM7_5141.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=7930973395 ops=80009465 p=12 *)
Lemma bsim_5141_00 : ~ halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_0LF0RD_1LC0LG_1LE---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 80009481). vm_cast_no_check (eq_refl (Some false)). Qed.
