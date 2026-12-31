(* BSIM7_15755.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15755) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15799469820389 ops=20075637 p=12 *)
Lemma bsim_15755_00 : halts (TM_from_str "1RB0RG_1RC1RA_1RD1LA_1RE1LA_1RF---_1LG1LF_1RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20075653). vm_cast_no_check (eq_refl (Some true)). Qed.
