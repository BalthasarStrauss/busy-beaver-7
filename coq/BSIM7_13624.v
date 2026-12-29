(* BSIM7_13624.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58508928291 ops=21974432 p=12 *)
Lemma bsim_13624_00 : halts (TM_from_str "1RB1RC_0LC1RE_0RA1LD_1LE0LA_1RF1LD_---0RG_1RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21974448). vm_cast_no_check (eq_refl (Some true)). Qed.
