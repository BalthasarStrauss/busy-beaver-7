(* BSIM7_6607.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50039984674908 ops=35728400 p=12 *)
Lemma bsim_6607_00 : halts (TM_from_str "1RB0LE_1RC1RF_1RD0LE_1LA0RG_1LA1LE_1RB0RA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35728416). vm_cast_no_check (eq_refl (Some true)). Qed.
