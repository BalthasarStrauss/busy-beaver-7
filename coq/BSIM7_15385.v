(* BSIM7_15385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7070888137677 ops=21242194 p=8 *)
Lemma bsim_15385_00 : halts (TM_from_str "1RB0LE_0RC---_0LD1RC_1LA1RB_1LF1RD_1RD1LG_1LC0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21242210). vm_cast_no_check (eq_refl (Some true)). Qed.
