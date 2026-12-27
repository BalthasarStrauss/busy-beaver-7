(* BSIM7_7893.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7893) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72271619766398 ops=33309428 p=7 *)
Lemma bsim_7893_00 : halts (TM_from_str "1RB0LD_1RC0RE_0LA0RC_1LF1RE_1LA1RB_0LE1LG_---1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 33309444). vm_cast_no_check (eq_refl (Some true)). Qed.
