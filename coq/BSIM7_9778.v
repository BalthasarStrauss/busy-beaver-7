(* BSIM7_9778.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9778) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179131133874 ops=42846815 p=6 *)
Lemma bsim_9778_00 : halts (TM_from_str "1RB1LF_1LC0RD_1RB1LB_0LA0RE_1LA1RD_0LE0LG_1RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42846831). vm_cast_no_check (eq_refl (Some true)). Qed.
