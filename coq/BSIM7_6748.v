(* BSIM7_6748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107557980073195 ops=31518093 p=7 *)
Lemma bsim_6748_00 : halts (TM_from_str "1RB0LD_1RC1RE_0RD0RC_0LE1LG_0RF1LC_1LE0LG_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31518109). vm_cast_no_check (eq_refl (Some true)). Qed.
