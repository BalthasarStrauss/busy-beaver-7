(* BSIM7_14359.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27213298661172 ops=24490970 p=12 *)
Lemma bsim_14359_00 : halts (TM_from_str "1RB1LC_0RC0LA_0RD0LF_1LE0LB_0LA---_1RC1LG_0LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24490986). vm_cast_no_check (eq_refl (Some true)). Qed.
