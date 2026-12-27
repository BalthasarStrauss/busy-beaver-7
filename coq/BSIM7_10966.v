(* BSIM7_10966.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10966) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169286713001138 ops=46401232 p=12 *)
Lemma bsim_10966_00 : halts (TM_from_str "1RB---_0RC0RG_1RD0LG_0RE1RC_1LF0LA_0LB0LF_0LE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46401248). vm_cast_no_check (eq_refl (Some true)). Qed.
