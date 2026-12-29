(* BSIM7_12634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19042661962 ops=22442813 p=5 *)
Lemma bsim_12634_00 : halts (TM_from_str "1RB0LG_1RC1RA_0RD0RA_1LE0RF_0LF---_1LG0RE_0RC0LA") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 22442829). vm_cast_no_check (eq_refl (Some true)). Qed.
