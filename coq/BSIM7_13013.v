(* BSIM7_13013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155505575677220 ops=27050854 p=12 *)
Lemma bsim_13013_00 : halts (TM_from_str "1RB0LA_0LC1RD_1RE1LA_0RC---_1RF0RG_1LF1RC_0RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27050870). vm_cast_no_check (eq_refl (Some true)). Qed.
