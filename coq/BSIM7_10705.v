(* BSIM7_10705.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19791509232086 ops=44869540 p=12 *)
Lemma bsim_10705_00 : halts (TM_from_str "1RB0LG_1RC0RC_1LD0RE_0LF0LE_1LA1LE_---0LA_0LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44869556). vm_cast_no_check (eq_refl (Some true)). Qed.
