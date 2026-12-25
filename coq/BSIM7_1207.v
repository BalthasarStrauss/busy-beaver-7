(* BSIM7_1207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53323421798667 ops=21374420 p=12 *)
Lemma bsim_1207_00 : halts (TM_from_str "1RB1RG_1RC0LF_1RD0LC_0RE---_1LF1RE_1LC0RA_1RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21374436). vm_cast_no_check (eq_refl (Some true)). Qed.
