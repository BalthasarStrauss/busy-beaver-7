(* BSIM7_7523.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16111822428393363 ops=378946198 p=12 *)
Lemma bsim_7523_00 : halts (TM_from_str "1RB0RA_1LC0LF_1LD0LB_1LE0RG_1RA0RC_1LG0RB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 378946214). vm_cast_no_check (eq_refl (Some true)). Qed.
