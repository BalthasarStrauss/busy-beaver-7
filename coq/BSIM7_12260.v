(* BSIM7_12260.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19409653411498 ops=22251552 p=12 *)
Lemma bsim_12260_00 : halts (TM_from_str "1RB0LG_0RC1RC_1RD0RA_0RE1RC_1RF0RD_1LA---_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22251568). vm_cast_no_check (eq_refl (Some true)). Qed.
