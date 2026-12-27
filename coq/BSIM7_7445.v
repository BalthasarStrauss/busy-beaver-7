(* BSIM7_7445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13712441962606 ops=22247324 p=12 *)
Lemma bsim_7445_00 : halts (TM_from_str "1RB0LF_0RC0LG_1RD0RC_1RE---_1LA0RG_0LE0LG_1LG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22247340). vm_cast_no_check (eq_refl (Some true)). Qed.
