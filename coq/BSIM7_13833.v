(* BSIM7_13833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913869663685 ops=22466231 p=12 *)
Lemma bsim_13833_00 : halts (TM_from_str "1RB0RA_1LC1LE_0LD0RD_1RA1LB_0LF1RF_1LD0LG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22466247). vm_cast_no_check (eq_refl (Some true)). Qed.
