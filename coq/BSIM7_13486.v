(* BSIM7_13486.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13486) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184430812028 ops=21268721 p=10 *)
Lemma bsim_13486_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RC_1LE0LF_1LG1LF_0LE1LE_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21268737). vm_cast_no_check (eq_refl (Some true)). Qed.
