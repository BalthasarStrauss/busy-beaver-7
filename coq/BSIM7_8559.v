(* BSIM7_8559.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8559) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46689130355 ops=24934462 p=12 *)
Lemma bsim_8559_00 : halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1RE0LF_1LF1LB_0RE0LG_1RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24934478). vm_cast_no_check (eq_refl (Some true)). Qed.
