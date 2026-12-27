(* BSIM7_6882.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107557969396395 ops=31518093 p=7 *)
Lemma bsim_6882_00 : halts (TM_from_str "1RB0LD_0LC1RE_0RD0RC_0LE1LG_0RF1LC_0LG0LE_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31518109). vm_cast_no_check (eq_refl (Some true)). Qed.
