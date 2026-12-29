(* BSIM7_5047.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5047) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=395638137629499 ops=70668036 p=12 *)
Lemma bsim_5047_00 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC0RG_1RA1RD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70668052). vm_cast_no_check (eq_refl (Some true)). Qed.
