(* BSIM7_9167.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9167) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923332576262 ops=32670320 p=12 *)
Lemma bsim_9167_00 : halts (TM_from_str "1RB1RE_1LC0LA_1LA1LD_1LC0LF_0RA0LF_---1LG_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32670336). vm_cast_no_check (eq_refl (Some true)). Qed.
