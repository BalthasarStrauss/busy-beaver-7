(* BSIM7_6835.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6835) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=197833227835 ops=220018028 p=4 *)
Lemma bsim_6835_00 : halts (TM_from_str "1RB1LG_0RC0RB_0RD0RA_1LE1LB_1RF---_1RC1LF_0LA0LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 220018044). vm_cast_no_check (eq_refl (Some true)). Qed.
