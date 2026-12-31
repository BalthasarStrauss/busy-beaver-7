(* BSIM7_18892.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18892) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25251113211148 ops=21142433 p=12 *)
Lemma bsim_18892_00 : halts (TM_from_str "1RB0RG_1LC0RB_1RG1LD_1RE0LD_1RA0RF_---1RA_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21142449). vm_cast_no_check (eq_refl (Some true)). Qed.
