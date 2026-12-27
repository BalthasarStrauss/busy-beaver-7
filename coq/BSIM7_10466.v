(* BSIM7_10466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2413856648210 ops=44634846 p=7 *)
Lemma bsim_10466_00 : halts (TM_from_str "1RB0RF_1LC0RD_0LG0LD_1LE1LF_1RA---_1LG0RF_1LA0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44634862). vm_cast_no_check (eq_refl (Some true)). Qed.
