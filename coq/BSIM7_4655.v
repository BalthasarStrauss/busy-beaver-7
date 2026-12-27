(* BSIM7_4655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1900981367883 ops=23381835 p=4 *)
Lemma bsim_4655_00 : halts (TM_from_str "1RB0RE_1LC1RB_0RD0LB_1RG1LE_1RF1RC_---0LE_0RA0RC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23381851). vm_cast_no_check (eq_refl (Some true)). Qed.
