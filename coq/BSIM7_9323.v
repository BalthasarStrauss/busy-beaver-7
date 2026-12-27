(* BSIM7_9323.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9323) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138126554645 ops=41771233 p=6 *)
Lemma bsim_9323_00 : halts (TM_from_str "1RB0RF_1RC1RG_0LD1LC_1RE0LC_0RE1RA_1LF1LD_---0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41771249). vm_cast_no_check (eq_refl (Some true)). Qed.
