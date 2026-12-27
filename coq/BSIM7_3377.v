(* BSIM7_3377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136058552478 ops=38653674 p=12 *)
Lemma bsim_3377_00 : halts (TM_from_str "1RB1RC_1LC1LD_1RD1LB_0LB1RE_1RF0RA_---0RG_1LD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38653690). vm_cast_no_check (eq_refl (Some true)). Qed.
