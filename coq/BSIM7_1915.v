(* BSIM7_1915.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1915) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6091391379533 ops=27713884 p=12 *)
Lemma bsim_1915_00 : halts (TM_from_str "1RB0LE_0RC0LC_1RD0RF_1LE1RC_1LA0LE_1RA1RG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27713900). vm_cast_no_check (eq_refl (Some true)). Qed.
