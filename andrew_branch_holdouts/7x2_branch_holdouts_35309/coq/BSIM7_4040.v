(* BSIM7_4040.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4040) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=231692435050977 ops=41513878 p=10 *)
Lemma bsim_4040_00 : halts (TM_from_str "1RB1RE_0LC0RA_1LC1LD_1RA0LF_0RD---_0LG0LD_1RD0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41513894). vm_cast_no_check (eq_refl (Some true)). Qed.
