(* BSIM7_2679.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2679) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22856112403180 ops=19282444 p=10 *)
Lemma bsim_2679_00 : halts (TM_from_str "1RB0LC_0RC0RD_1LA0RC_1LE0RC_1LF---_0LE0LG_1LC0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 19282460). vm_cast_no_check (eq_refl (Some true)). Qed.
