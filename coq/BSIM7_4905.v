(* BSIM7_4905.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32606310644 ops=25112514 p=12 *)
Lemma bsim_4905_00 : halts (TM_from_str "1RB0LE_1LC1RA_0RE0RD_---1LB_1RF1LA_1RG1RC_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25112530). vm_cast_no_check (eq_refl (Some true)). Qed.
