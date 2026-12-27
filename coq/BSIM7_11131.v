(* BSIM7_11131.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11131) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31714800074449 ops=38094689 p=12 *)
Lemma bsim_11131_00 : halts (TM_from_str "1RB0RF_1LC0RD_0LF1LD_1RE1LD_---1RA_1RG1LC_0LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38094705). vm_cast_no_check (eq_refl (Some true)). Qed.
