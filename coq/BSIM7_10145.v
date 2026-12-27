(* BSIM7_10145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=470946074671 ops=32480480 p=6 *)
Lemma bsim_10145_00 : halts (TM_from_str "1RB0LG_1RC1RA_1RD0RB_1LE0RA_0RA0LF_1RG0LD_0LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32480496). vm_cast_no_check (eq_refl (Some true)). Qed.
