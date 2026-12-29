(* BSIM7_6749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1511793687970209 ops=196385614 p=12 *)
Lemma bsim_6749_00 : halts (TM_from_str "1RB---_1RC1RG_1RD0LF_1RE1RG_1RF0RA_1LC1LF_1RB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 196385630). vm_cast_no_check (eq_refl (Some true)). Qed.
