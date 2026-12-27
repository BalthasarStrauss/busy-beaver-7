(* BSIM7_7337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33529124568 ops=20704925 p=12 *)
Lemma bsim_7337_00 : halts (TM_from_str "1RB0LE_1LC0RC_0LD1LC_1RA1RD_1LF1LA_0RG0RB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20704941). vm_cast_no_check (eq_refl (Some true)). Qed.
