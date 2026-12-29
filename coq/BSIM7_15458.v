(* BSIM7_15458.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19360128557693 ops=20815962 p=12 *)
Lemma bsim_15458_00 : halts (TM_from_str "1RB0LF_1RC1RB_0RD0RC_0LE0LG_1LA1LF_1LD1LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20815978). vm_cast_no_check (eq_refl (Some true)). Qed.
