(* BSIM7_5578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61826520032513 ops=26670502 p=7 *)
Lemma bsim_5578_00 : halts (TM_from_str "1RB1LG_1LC0RA_1RB1LD_0LE---_0LB1LF_1LA0LB_0RB1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26670518). vm_cast_no_check (eq_refl (Some true)). Qed.
