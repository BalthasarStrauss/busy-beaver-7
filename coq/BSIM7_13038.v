(* BSIM7_13038.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13038) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144252852065 ops=30515878 p=10 *)
Lemma bsim_13038_00 : halts (TM_from_str "1RB1LA_0RC1LE_1RD0LA_1LA0RB_0LG0LF_1LB1LF_---0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30515894). vm_cast_no_check (eq_refl (Some true)). Qed.
