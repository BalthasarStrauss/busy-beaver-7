(* BSIM7_427.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 427) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=779561128106 ops=4963000 p=12 *)
Lemma bsim_427_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4963016). vm_cast_no_check (eq_refl (Some true)). Qed.
