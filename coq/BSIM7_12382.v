(* BSIM7_12382.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113677299412393 ops=36601936 p=4 *)
Lemma bsim_12382_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LD0RA_1RE1LA_0RD---_1RG1LG_1RA0LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 36601952). vm_cast_no_check (eq_refl (Some true)). Qed.
