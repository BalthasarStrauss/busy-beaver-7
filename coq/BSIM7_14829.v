(* BSIM7_14829.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9891222640943 ops=26081095 p=9 *)
Lemma bsim_14829_00 : halts (TM_from_str "1RB0RG_1RC1RA_0LD0RC_1LA0RE_0LF---_0LC1LF_1RD1LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 26081111). vm_cast_no_check (eq_refl (Some true)). Qed.
