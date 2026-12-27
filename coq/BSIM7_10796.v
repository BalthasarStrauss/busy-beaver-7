(* BSIM7_10796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144731187624201 ops=45313511 p=10 *)
Lemma bsim_10796_00 : halts (TM_from_str "1RB1LE_1RC1LD_1RD---_1LE0RG_1LC0LF_0LE1LA_1LC1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45313527). vm_cast_no_check (eq_refl (Some true)). Qed.
