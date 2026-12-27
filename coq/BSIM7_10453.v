(* BSIM7_10453.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10453) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26774749621383 ops=44578191 p=8 *)
Lemma bsim_10453_00 : halts (TM_from_str "1RB1LE_0RC1LG_1LD1RE_0LA0LB_1LD0RF_0LF0RD_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44578207). vm_cast_no_check (eq_refl (Some true)). Qed.
