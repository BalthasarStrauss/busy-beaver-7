(* BSIM7_11922.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63671322852891 ops=35486292 p=10 *)
Lemma bsim_11922_00 : halts (TM_from_str "1RB---_1RC1LF_0RD1RB_1RE0RB_1LC1RA_1LG0LF_1RC0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35486308). vm_cast_no_check (eq_refl (Some true)). Qed.
