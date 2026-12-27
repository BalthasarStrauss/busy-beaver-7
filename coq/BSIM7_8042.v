(* BSIM7_8042.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8042) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92948337880 ops=28496492 p=12 *)
Lemma bsim_8042_00 : halts (TM_from_str "1RB1RE_1RC1LF_1LD0RB_0LG0RA_1LB0LC_1LG---_0LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28496508). vm_cast_no_check (eq_refl (Some true)). Qed.
