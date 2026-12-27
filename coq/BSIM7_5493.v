(* BSIM7_5493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48036509614346 ops=35006395 p=10 *)
Lemma bsim_5493_00 : halts (TM_from_str "1RB1RE_0RC0LE_1RD0RC_1LA0RF_0LB1LE_1RG0RA_---1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35006411). vm_cast_no_check (eq_refl (Some true)). Qed.
