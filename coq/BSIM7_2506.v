(* BSIM7_2506.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112417948695065 ops=34448126 p=12 *)
Lemma bsim_2506_00 : halts (TM_from_str "1RB---_0LC0RB_0RA0RD_1LE0RE_0LF0RA_0LG0RD_1RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34448142). vm_cast_no_check (eq_refl (Some true)). Qed.
