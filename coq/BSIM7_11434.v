(* BSIM7_11434.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=494131226113778 ops=47350915 p=12 *)
Lemma bsim_11434_00 : halts (TM_from_str "1RB1RD_1LC0RD_1LA0LC_1RE1RA_0RG1RF_0LG---_0RB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47350931). vm_cast_no_check (eq_refl (Some true)). Qed.
