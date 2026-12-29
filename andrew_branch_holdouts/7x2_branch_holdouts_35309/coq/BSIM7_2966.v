(* BSIM7_2966.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2966) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36110684129 ops=26151919 p=12 *)
Lemma bsim_2966_00 : halts (TM_from_str "1RB0LE_1LC1RB_0LE1RD_1LG0RC_1LF---_1RA0LD_0LF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.
