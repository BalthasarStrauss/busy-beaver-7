(* BSIM7_10686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75318874007674 ops=42252444 p=12 *)
Lemma bsim_10686_00 : halts (TM_from_str "1RB1RC_0LC1RA_1LF1RD_0RE0RG_1RC0LG_0RB0LF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42252460). vm_cast_no_check (eq_refl (Some true)). Qed.
