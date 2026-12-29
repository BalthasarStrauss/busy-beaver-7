(* BSIM7_7873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1060856256523 ops=618114363 p=5 *)
Lemma bsim_7873_00 : halts (TM_from_str "1RB0LA_1LC0RB_1RE1LD_1LA0LF_---1RA_1LE0LG_0RG0LB") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 618114379). vm_cast_no_check (eq_refl (Some true)). Qed.
