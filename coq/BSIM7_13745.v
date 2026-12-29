(* BSIM7_13745.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45591135973352 ops=20383622 p=12 *)
Lemma bsim_13745_00 : halts (TM_from_str "1RB0LC_1RC1LG_1LD0RB_0LF0RE_1LB1LC_1LE0LA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20383638). vm_cast_no_check (eq_refl (Some true)). Qed.
