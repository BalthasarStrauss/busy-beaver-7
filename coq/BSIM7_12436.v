(* BSIM7_12436.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12436) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28450635400717 ops=21415870 p=10 *)
Lemma bsim_12436_00 : halts (TM_from_str "1RB0LE_0RC1RE_0RD1RG_0LE---_1RF0LG_0LG1RG_0RA1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21415886). vm_cast_no_check (eq_refl (Some true)). Qed.
