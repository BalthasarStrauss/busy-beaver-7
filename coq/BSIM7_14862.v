(* BSIM7_14862.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14862) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31622710471871 ops=22767821 p=12 *)
Lemma bsim_14862_00 : halts (TM_from_str "1RB0RD_1LC---_1LF1RD_1RF1LE_0RE0LD_1RG1RC_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22767837). vm_cast_no_check (eq_refl (Some true)). Qed.
