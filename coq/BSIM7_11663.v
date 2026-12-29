(* BSIM7_11663.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160508558939 ops=47519202 p=12 *)
Lemma bsim_11663_00 : halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_1LE0LE_0LF1LC_1RB0RC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47519218). vm_cast_no_check (eq_refl (Some true)). Qed.
