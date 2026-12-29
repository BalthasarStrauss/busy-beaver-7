(* BSIM7_1895.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1895) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2859461299575 ops=7267376 p=12 *)
Lemma bsim_1895_00 : halts (TM_from_str "1RB0LE_1LC0RG_1RE1LD_0LB0LG_0LF0RE_0RC1LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7267392). vm_cast_no_check (eq_refl (Some true)). Qed.
