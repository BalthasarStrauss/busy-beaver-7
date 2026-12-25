(* BSIM7_389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=573296842272 ops=98457276 p=12 *)
Lemma bsim_389_00 : halts (TM_from_str "1RB1RC_0LC1RE_1LE1LD_1LC0LA_0LF1RG_1RA1RA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 98457292). vm_cast_no_check (eq_refl (Some true)). Qed.
