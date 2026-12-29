(* BSIM7_14594.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36555650368 ops=23201917 p=12 *)
Lemma bsim_14594_00 : halts (TM_from_str "1RB1LF_0RC1LF_1LD0RA_1LE1LG_1LF1LD_0LA1RC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23201933). vm_cast_no_check (eq_refl (Some true)). Qed.
