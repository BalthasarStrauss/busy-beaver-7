(* BSIM7_14768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35683129462713 ops=22557140 p=8 *)
Lemma bsim_14768_00 : halts (TM_from_str "1RB0LF_1LC1RA_---0RD_1RE1RD_0RF0RB_1LG1LF_0LA1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22557156). vm_cast_no_check (eq_refl (Some true)). Qed.
