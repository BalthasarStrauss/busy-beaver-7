(* BSIM7_16210.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16210) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39254338125 ops=20877614 p=12 *)
Lemma bsim_16210_00 : halts (TM_from_str "1RB0RF_0LC1RA_---1LD_1LE1LB_0RB1LB_1LE1LG_0LF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20877630). vm_cast_no_check (eq_refl (Some true)). Qed.
