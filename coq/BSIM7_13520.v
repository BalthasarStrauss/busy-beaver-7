(* BSIM7_13520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195484527950081 ops=24699582 p=12 *)
Lemma bsim_13520_00 : halts (TM_from_str "1RB0LG_1LB1LC_0LD0RC_1LE0RF_1LF0LE_1RD0RA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24699598). vm_cast_no_check (eq_refl (Some true)). Qed.
