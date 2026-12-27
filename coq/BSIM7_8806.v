(* BSIM7_8806.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8806) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=201490525000553 ops=40585720 p=10 *)
Lemma bsim_8806_00 : halts (TM_from_str "1RB---_1RC1RB_0RD0RG_1LE0LA_1LF0LE_0LG1LE_0RA1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40585736). vm_cast_no_check (eq_refl (Some true)). Qed.
