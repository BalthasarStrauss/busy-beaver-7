(* BSIM7_11122.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11122) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82593346091088 ops=36516130 p=10 *)
Lemma bsim_11122_00 : halts (TM_from_str "1RB0LC_1RC1RD_1LA1LC_1RE0RE_0RA1RF_0RG1RA_---1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36516146). vm_cast_no_check (eq_refl (Some true)). Qed.
