(* BSIM7_11440.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11440) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=183472739725 ops=47398645 p=12 *)
Lemma bsim_11440_00 : halts (TM_from_str "1RB1RC_1LC1RA_1LD0RA_1LE1LC_1LF0LD_1RG---_1LB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47398661). vm_cast_no_check (eq_refl (Some true)). Qed.
