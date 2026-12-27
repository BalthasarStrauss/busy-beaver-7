(* BSIM7_4360.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4360) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923342913831 ops=33194281 p=12 *)
Lemma bsim_4360_00 : halts (TM_from_str "1RB1RF_1LC0RG_---1RD_1LE1LD_1LF1RG_1RA0LB_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33194297). vm_cast_no_check (eq_refl (Some true)). Qed.
