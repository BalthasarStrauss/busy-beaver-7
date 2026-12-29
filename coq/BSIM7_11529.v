(* BSIM7_11529.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11529) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54001589131190 ops=25757836 p=12 *)
Lemma bsim_11529_00 : halts (TM_from_str "1RB---_1RC0LF_0RD0LB_1RE0LD_0RF0RB_1LG1RA_0LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25757852). vm_cast_no_check (eq_refl (Some true)). Qed.
