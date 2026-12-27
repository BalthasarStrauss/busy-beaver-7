(* BSIM7_8976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31781964043 ops=41262441 p=12 *)
Lemma bsim_8976_00 : halts (TM_from_str "1RB0RE_0RC1RC_1LD1RA_1LE---_0RF0LF_1RA0LG_1RB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41262457). vm_cast_no_check (eq_refl (Some true)). Qed.
