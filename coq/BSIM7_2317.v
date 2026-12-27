(* BSIM7_2317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36286976042450 ops=32382461 p=12 *)
Lemma bsim_2317_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_0LA1LE_1LE0LG_1LG1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32382477). vm_cast_no_check (eq_refl (Some true)). Qed.
