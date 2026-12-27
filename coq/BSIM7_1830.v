(* BSIM7_1830.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74902589933306 ops=26689198 p=10 *)
Lemma bsim_1830_00 : halts (TM_from_str "1RB1RC_0RC---_0RD1LF_1RE0LD_1LA0RF_1RG1LD_1RD0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26689214). vm_cast_no_check (eq_refl (Some true)). Qed.
