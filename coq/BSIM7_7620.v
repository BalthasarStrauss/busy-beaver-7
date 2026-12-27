(* BSIM7_7620.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60017365902 ops=26084987 p=12 *)
Lemma bsim_7620_00 : halts (TM_from_str "1RB1RC_0LC0RD_0RA1LD_1LE0LA_1RF1LF_1LB0LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26085003). vm_cast_no_check (eq_refl (Some true)). Qed.
