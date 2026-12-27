(* BSIM7_2628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23808090674 ops=32523473 p=6 *)
Lemma bsim_2628_00 : halts (TM_from_str "1RB0RG_0RC1RA_1LD1LE_1RC---_0LB1LF_0LA0LC_1LE0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32523489). vm_cast_no_check (eq_refl (Some true)). Qed.
