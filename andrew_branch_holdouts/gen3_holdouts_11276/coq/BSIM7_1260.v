(* BSIM7_1260.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019824193 ops=88784011 p=9 *)
Lemma bsim_1260_00 : halts (TM_from_str "1RB---_1LB1RC_1RD1RC_1LE0RB_0RA0LF_1LD0LG_1RD1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88784027). vm_cast_no_check (eq_refl (Some true)). Qed.
