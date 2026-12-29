(* BSIM7_1840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1477442603584 ops=6197370 p=12 *)
Lemma bsim_1840_00 : halts (TM_from_str "1RB---_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1LE1LG_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6197386). vm_cast_no_check (eq_refl (Some true)). Qed.
