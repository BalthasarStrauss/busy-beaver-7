(* BSIM7_15439.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15439) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30217249032845 ops=26504540 p=12 *)
Lemma bsim_15439_00 : halts (TM_from_str "1RB0RG_1LC1LB_0RD0LB_1RE1RD_0LC0RF_1RC0RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26504556). vm_cast_no_check (eq_refl (Some true)). Qed.
