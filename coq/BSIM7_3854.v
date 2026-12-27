(* BSIM7_3854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=460267810144434 ops=30337284 p=10 *)
Lemma bsim_3854_00 : halts (TM_from_str "1RB0RD_1RC---_0RD1LF_1RE1RD_0RF0RA_1RG0LA_1LC0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30337300). vm_cast_no_check (eq_refl (Some true)). Qed.
