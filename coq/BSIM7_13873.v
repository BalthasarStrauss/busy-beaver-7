(* BSIM7_13873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60445648662171 ops=20751315 p=12 *)
Lemma bsim_13873_00 : halts (TM_from_str "1RB0LF_0LC---_1RE1RD_1RC0RC_1LA0RA_1LD0LG_0LG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20751331). vm_cast_no_check (eq_refl (Some true)). Qed.
