(* BSIM7_11463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=225120593237340 ops=47454538 p=12 *)
Lemma bsim_11463_00 : halts (TM_from_str "1RB1LF_1LC0LF_1LE0RD_0RC1RD_0LA---_1LB1LG_0RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47454554). vm_cast_no_check (eq_refl (Some true)). Qed.
