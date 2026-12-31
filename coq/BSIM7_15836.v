(* BSIM7_15836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25948032000838 ops=27589575 p=12 *)
Lemma bsim_15836_00 : halts (TM_from_str "1RB---_1LC0LF_0LD1LB_1LE0LA_1RC1RG_1RG0LA_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27589591). vm_cast_no_check (eq_refl (Some true)). Qed.
