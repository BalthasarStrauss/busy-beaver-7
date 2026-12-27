(* BSIM7_7240.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17277071038378 ops=23107587 p=7 *)
Lemma bsim_7240_00 : halts (TM_from_str "1RB1RC_1RC0LB_1LC1RD_---1RE_1LF0RG_0RA1LB_0RE1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23107603). vm_cast_no_check (eq_refl (Some true)). Qed.
