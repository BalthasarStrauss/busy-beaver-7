(* BSIM7_1267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060084109 ops=88784011 p=9 *)
Lemma bsim_1267_00 : halts (TM_from_str "1RB1RD_1RC---_0LA1RC_1RE1LD_1LF0RC_1LA0LG_0LF0LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88784027). vm_cast_no_check (eq_refl (Some true)). Qed.
