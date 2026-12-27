(* BSIM7_2159.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2159) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3905915071380 ops=30570328 p=6 *)
Lemma bsim_2159_00 : halts (TM_from_str "1RB1RA_1RC0LC_0LD0RG_0RF1LE_1LF1LD_1LG0LB_1RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 30570344). vm_cast_no_check (eq_refl (Some true)). Qed.
