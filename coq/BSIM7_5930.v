(* BSIM7_5930.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43601564310122 ops=22667093 p=12 *)
Lemma bsim_5930_00 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_1LF0LG_0LA0LF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22667109). vm_cast_no_check (eq_refl (Some true)). Qed.
