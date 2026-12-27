(* BSIM7_10472.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737622582534 ops=44652075 p=12 *)
Lemma bsim_10472_00 : halts (TM_from_str "1RB0LG_1LC1RC_1RC1RD_0RA1RE_0RF---_1LG1LG_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44652091). vm_cast_no_check (eq_refl (Some true)). Qed.
