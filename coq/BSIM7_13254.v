(* BSIM7_13254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=165663120632650 ops=38959740 p=12 *)
Lemma bsim_13254_00 : halts (TM_from_str "1RB0LA_1LC0RC_0LD1LA_0RE1RE_1RF0RD_1RA0RG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38959756). vm_cast_no_check (eq_refl (Some true)). Qed.
