(* BSIM7_9738.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9738) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=705753386395621 ops=42761827 p=12 *)
Lemma bsim_9738_00 : halts (TM_from_str "1RB1RA_0LC0RC_1RE1LD_0LB1LG_0RA0LF_1LB1LF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42761843). vm_cast_no_check (eq_refl (Some true)). Qed.
