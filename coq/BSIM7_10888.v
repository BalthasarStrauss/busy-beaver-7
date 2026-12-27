(* BSIM7_10888.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10888) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138329074295 ops=45900844 p=12 *)
Lemma bsim_10888_00 : halts (TM_from_str "1RB0LD_1RC1RD_0LD0LG_0RB1LE_1LF0LB_0RA1LC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45900860). vm_cast_no_check (eq_refl (Some true)). Qed.
