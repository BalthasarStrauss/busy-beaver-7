(* BSIM7_18373.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28476927529 ops=23029703 p=12 *)
Lemma bsim_18373_00 : halts (TM_from_str "1RB0LE_1LC1RA_0RE0RD_---1LB_1RF1LA_1RG0RD_1LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029719). vm_cast_no_check (eq_refl (Some true)). Qed.
