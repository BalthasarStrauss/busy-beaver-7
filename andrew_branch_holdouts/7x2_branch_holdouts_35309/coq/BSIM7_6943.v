(* BSIM7_6943.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6943) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120395185745 ops=230370458 p=4 *)
Lemma bsim_6943_00 : halts (TM_from_str "1RB0LE_0RC---_1RD0LA_0RE0RA_1LF1RD_0LG0LF_0LA0LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 230370474). vm_cast_no_check (eq_refl (Some true)). Qed.
