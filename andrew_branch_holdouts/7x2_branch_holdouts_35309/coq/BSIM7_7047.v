(* BSIM7_7047.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7047) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1366825969691 ops=257903016 p=6 *)
Lemma bsim_7047_00 : halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LE1RF_1LC---_0RA1RE_1RA0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 257903032). vm_cast_no_check (eq_refl (Some true)). Qed.
