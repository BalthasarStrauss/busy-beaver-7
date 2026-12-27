(* BSIM7_8851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128197617599 ops=40802620 p=12 *)
Lemma bsim_8851_00 : halts (TM_from_str "1RB1RC_1LC1RE_1LG0RD_0RA1LE_1LF1RA_1LB0LC_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40802636). vm_cast_no_check (eq_refl (Some true)). Qed.
