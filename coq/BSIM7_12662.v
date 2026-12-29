(* BSIM7_12662.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12662) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41660394992834 ops=26436185 p=12 *)
Lemma bsim_12662_00 : halts (TM_from_str "1RB1RD_1LC0RB_1LF1RA_0LE1LB_1RA1LD_1LD0LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26436201). vm_cast_no_check (eq_refl (Some true)). Qed.
