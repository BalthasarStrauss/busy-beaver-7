(* BSIM7_4482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51195416429 ops=32021491 p=12 *)
Lemma bsim_4482_00 : halts (TM_from_str "1RB0LG_0RC1LB_1RD1RC_0LE0LG_---1LF_0LA1LD_1LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32021507). vm_cast_no_check (eq_refl (Some true)). Qed.
