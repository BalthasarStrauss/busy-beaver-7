(* BSIM7_17796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46385867009715 ops=20930760 p=12 *)
Lemma bsim_17796_00 : halts (TM_from_str "1RB0RE_1RC1RA_1LD1LF_0LE1LD_1RB0LG_---0LA_1LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20930776). vm_cast_no_check (eq_refl (Some true)). Qed.
