(* BSIM7_15109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30337017251154 ops=20739308 p=12 *)
Lemma bsim_15109_00 : halts (TM_from_str "1RB1LD_1RC1RB_0LD1RE_---1LE_0LG0LF_1LA1RC_1LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20739324). vm_cast_no_check (eq_refl (Some true)). Qed.
