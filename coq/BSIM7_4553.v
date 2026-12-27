(* BSIM7_4553.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37647560214300 ops=25083438 p=12 *)
Lemma bsim_4553_00 : halts (TM_from_str "1RB0RG_1RC0RA_1RD0LC_1LE1RF_1LA1LC_---0RE_0LB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25083454). vm_cast_no_check (eq_refl (Some true)). Qed.
