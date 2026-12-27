(* BSIM7_9946.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158499929239916 ops=43480561 p=12 *)
Lemma bsim_9946_00 : halts (TM_from_str "1RB0RA_1LC0RE_---0LD_0LE1LF_1RA1LD_1LG0LB_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43480577). vm_cast_no_check (eq_refl (Some true)). Qed.
