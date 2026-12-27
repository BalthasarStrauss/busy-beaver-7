(* BSIM7_5039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26474016805218 ops=30126226 p=12 *)
Lemma bsim_5039_00 : halts (TM_from_str "1RB0LD_1RC0RA_1RD1RG_1RE0LB_0LF---_1LB1LF_0RC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30126242). vm_cast_no_check (eq_refl (Some true)). Qed.
