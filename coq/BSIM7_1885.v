(* BSIM7_1885.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1885) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36168928681 ops=27247302 p=12 *)
Lemma bsim_1885_00 : halts (TM_from_str "1RB1RD_0LC0RA_1RC1LB_1LE0RG_1LF0LD_1RD---_1RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27247318). vm_cast_no_check (eq_refl (Some true)). Qed.
