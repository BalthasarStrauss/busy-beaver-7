(* BSIM7_17971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=166802019352353 ops=20505244 p=12 *)
Lemma bsim_17971_00 : halts (TM_from_str "1RB0LG_1RC1RA_1LD0RE_1RA1LE_0RA1LF_1LA---_0LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20505260). vm_cast_no_check (eq_refl (Some true)). Qed.
