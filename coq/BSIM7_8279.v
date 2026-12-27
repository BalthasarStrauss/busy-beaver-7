(* BSIM7_8279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=257222756409591 ops=38929268 p=12 *)
Lemma bsim_8279_00 : halts (TM_from_str "1RB---_1RC1RF_0RD0RD_1LE0RB_1LB0LG_0LD1LF_0LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38929284). vm_cast_no_check (eq_refl (Some true)). Qed.
