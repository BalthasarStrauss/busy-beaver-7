(* BSIM7_1466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85506979291637 ops=23757832 p=12 *)
Lemma bsim_1466_00 : halts (TM_from_str "1RB1LA_1RC0LB_0RD0RG_1RE1LA_0RF---_1LF1RA_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23757848). vm_cast_no_check (eq_refl (Some true)). Qed.
