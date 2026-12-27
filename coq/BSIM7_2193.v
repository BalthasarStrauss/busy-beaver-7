(* BSIM7_2193.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2193) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=221255236293284 ops=30930006 p=9 *)
Lemma bsim_2193_00 : halts (TM_from_str "1RB1LD_1LC0RD_1RE0RA_1LB1RC_---0LF_1RE1LG_1RD1LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 30930022). vm_cast_no_check (eq_refl (Some true)). Qed.
