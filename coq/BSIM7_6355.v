(* BSIM7_6355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74952916966547 ops=36310102 p=6 *)
Lemma bsim_6355_00 : halts (TM_from_str "1RB0RD_1RC0LB_0RD1RE_1LD1LB_1RF0RA_1RA1RG_---1LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36310118). vm_cast_no_check (eq_refl (Some true)). Qed.
