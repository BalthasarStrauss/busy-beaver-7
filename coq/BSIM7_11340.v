(* BSIM7_11340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142085857493 ops=46931012 p=6 *)
Lemma bsim_11340_00 : halts (TM_from_str "1RB---_0RC0LE_1RD0RG_1RE1RC_1LF1LG_1LG0LF_0LA0RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 46931028). vm_cast_no_check (eq_refl (Some true)). Qed.
