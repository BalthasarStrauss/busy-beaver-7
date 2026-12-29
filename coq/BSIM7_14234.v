(* BSIM7_14234.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184439200710 ops=21268721 p=10 *)
Lemma bsim_14234_00 : halts (TM_from_str "1RB1RE_0RC0RB_1RD1RC_1LE0LF_1LG1LF_0LE1LE_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21268737). vm_cast_no_check (eq_refl (Some true)). Qed.
