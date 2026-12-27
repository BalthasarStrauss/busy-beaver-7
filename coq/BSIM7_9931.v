(* BSIM7_9931.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9931) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=162522574131 ops=43390300 p=6 *)
Lemma bsim_9931_00 : halts (TM_from_str "1RB0LB_1RC0RD_0LD1RA_0RA1LE_0LA1LF_0LG1LE_0RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43390316). vm_cast_no_check (eq_refl (Some true)). Qed.
