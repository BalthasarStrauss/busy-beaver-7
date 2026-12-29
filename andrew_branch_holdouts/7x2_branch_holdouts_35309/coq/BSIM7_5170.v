(* BSIM7_5170.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47529303180 ops=84768218 p=4 *)
Lemma bsim_5170_00 : halts (TM_from_str "1RB1LG_0RC0RB_0RD0RA_1LE0LE_1LF---_1RC1LF_0LA0LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 84768234). vm_cast_no_check (eq_refl (Some true)). Qed.
