(* BSIM7_3946.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104238711659330 ops=25730253 p=12 *)
Lemma bsim_3946_00 : halts (TM_from_str "1RB1LD_1RC0RA_1RD0LC_1RE1RG_1LF1RB_1LC0LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25730269). vm_cast_no_check (eq_refl (Some true)). Qed.
