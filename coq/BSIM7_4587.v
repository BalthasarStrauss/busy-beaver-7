(* BSIM7_4587.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45754769184610 ops=29844446 p=12 *)
Lemma bsim_4587_00 : halts (TM_from_str "1RB0RG_0LC1RB_1RF0RD_1RE---_1LF1RA_1LG0LF_1RC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29844462). vm_cast_no_check (eq_refl (Some true)). Qed.
