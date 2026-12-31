(* BSIM7_17482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15590883754906 ops=23067702 p=12 *)
Lemma bsim_17482_00 : halts (TM_from_str "1RB0RA_1LC1RA_0LA0LD_1LE0RC_1RA0LF_0LE1LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23067718). vm_cast_no_check (eq_refl (Some true)). Qed.
