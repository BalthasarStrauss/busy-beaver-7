(* BSIM7_15419.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15419) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16495969608833 ops=24530646 p=4 *)
Lemma bsim_15419_00 : halts (TM_from_str "1RB0LC_1RC0LG_1RD1RB_1RE0RA_1LF---_1RG1LG_1RB0LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24530662). vm_cast_no_check (eq_refl (Some true)). Qed.
