(* BSIM7_3076.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3076) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29382591646784 ops=36754960 p=12 *)
Lemma bsim_3076_00 : halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LE0RA_0LG0LF_0RA1LG_0LB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36754976). vm_cast_no_check (eq_refl (Some true)). Qed.
