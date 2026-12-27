(* BSIM7_6762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49638849979333 ops=34408351 p=12 *)
Lemma bsim_6762_00 : halts (TM_from_str "1RB0RA_0LC0LE_1RA1LD_1LE1LF_0LC0RC_0LG---_1LD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34408367). vm_cast_no_check (eq_refl (Some true)). Qed.
