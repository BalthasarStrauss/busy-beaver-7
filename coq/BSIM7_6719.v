(* BSIM7_6719.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32695865750010 ops=28287676 p=7 *)
Lemma bsim_6719_00 : halts (TM_from_str "1RB0LA_1LC---_1LE1RD_1RF1RC_1LF1RC_0RG1RA_0RE0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 28287692). vm_cast_no_check (eq_refl (Some true)). Qed.
