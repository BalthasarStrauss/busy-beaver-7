(* BSIM7_13682.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11044953066909 ops=20145752 p=12 *)
Lemma bsim_13682_00 : halts (TM_from_str "1RB0RE_1LC0RF_1LE1LD_0LB0RG_0LF1RD_1RA1RF_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20145768). vm_cast_no_check (eq_refl (Some true)). Qed.
