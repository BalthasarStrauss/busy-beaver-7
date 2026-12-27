(* BSIM7_9087.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9087) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19182025172106 ops=22774652 p=12 *)
Lemma bsim_9087_00 : halts (TM_from_str "1RB0RA_1RC1LA_1RD1RB_1LE0RB_1RA0LF_---1LG_0LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22774668). vm_cast_no_check (eq_refl (Some true)). Qed.
