(* BSIM7_1841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1969925179772 ops=6197370 p=12 *)
Lemma bsim_1841_00 : halts (TM_from_str "1RB---_1RC1LF_1RD0RC_0RE0LG_0LF0LA_1LG1LE_0LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6197386). vm_cast_no_check (eq_refl (Some true)). Qed.
