(* BSIM7_4205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30217234374361 ops=26504540 p=12 *)
Lemma bsim_4205_00 : halts (TM_from_str "1RB1RG_1LC1LB_0RD0LB_1RE1RD_0LC0RF_1RC0RA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26504556). vm_cast_no_check (eq_refl (Some true)). Qed.
