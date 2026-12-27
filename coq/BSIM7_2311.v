(* BSIM7_2311.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=285001462007134 ops=32212201 p=12 *)
Lemma bsim_2311_00 : halts (TM_from_str "1RB1LG_0RC1LF_1LD0RB_1LE---_1LF0LA_0LA1LE_1LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32212217). vm_cast_no_check (eq_refl (Some true)). Qed.
