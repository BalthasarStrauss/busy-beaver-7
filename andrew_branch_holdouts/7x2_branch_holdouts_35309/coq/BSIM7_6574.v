(* BSIM7_6574.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6574) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1634629443008399 ops=122441439 p=12 *)
Lemma bsim_6574_00 : halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_0LE1LF_0RF0RA_1LB---_0LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 122441455). vm_cast_no_check (eq_refl (Some true)). Qed.
