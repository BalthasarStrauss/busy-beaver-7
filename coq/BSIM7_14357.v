(* BSIM7_14357.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13211174517037 ops=24480938 p=6 *)
Lemma bsim_14357_00 : halts (TM_from_str "1RB0LF_1RC1RG_1RD0RB_1LE0RA_0LC0LA_1LA0LD_0RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24480954). vm_cast_no_check (eq_refl (Some true)). Qed.
