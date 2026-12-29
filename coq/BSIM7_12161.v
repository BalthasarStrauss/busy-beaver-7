(* BSIM7_12161.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8016884148492 ops=30784671 p=8 *)
Lemma bsim_12161_00 : halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LC0LD_1LG0RA_0RD---_0LF0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30784687). vm_cast_no_check (eq_refl (Some true)). Qed.
