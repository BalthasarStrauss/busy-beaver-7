(* BSIM7_7927.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7927) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39358810197432407 ops=987938263 p=8 *)
Lemma bsim_7927_00 : halts (TM_from_str "1RB0RC_1RC1RG_0LD0RB_---0LE_1LB0LF_1LE1LG_1LD0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 987938279). vm_cast_no_check (eq_refl (Some true)). Qed.
