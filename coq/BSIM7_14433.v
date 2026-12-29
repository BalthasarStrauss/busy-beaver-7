(* BSIM7_14433.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14433) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26600986429538 ops=22103785 p=12 *)
Lemma bsim_14433_00 : halts (TM_from_str "1RB0RD_0LC0RB_1RA1LC_1LE1LB_0RF0LG_---0LD_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22103801). vm_cast_no_check (eq_refl (Some true)). Qed.
