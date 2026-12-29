(* BSIM7_6112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34004535100 ops=89235667 p=4 *)
Lemma bsim_6112_00 : halts (TM_from_str "1RB1LG_0RC0RB_0RD0RA_1LE0RC_0LF---_1LG0RD_0LA0LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 89235683). vm_cast_no_check (eq_refl (Some true)). Qed.
