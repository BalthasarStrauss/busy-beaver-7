(* BSIM7_2309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=342001734779014 ops=32212201 p=12 *)
Lemma bsim_2309_00 : halts (TM_from_str "1RB1LG_0RC1LE_1LD0RB_1RB---_0LA1LF_1LE0RB_1LC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32212217). vm_cast_no_check (eq_refl (Some true)). Qed.
