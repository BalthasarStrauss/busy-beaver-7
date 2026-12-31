(* BSIM7_16586.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16586) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43980620300274 ops=22325886 p=12 *)
Lemma bsim_16586_00 : halts (TM_from_str "1RB---_0LC1RE_1LD1RD_0RE0LG_1RF0RA_1RC0LF_1RF0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22325902). vm_cast_no_check (eq_refl (Some true)). Qed.
