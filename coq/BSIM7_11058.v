(* BSIM7_11058.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11058) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123363253769598 ops=26076113 p=10 *)
Lemma bsim_11058_00 : halts (TM_from_str "1RB0RA_0RC---_1LD1RC_0LE0RF_1LG1LF_1LE0LG_0LA1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26076129). vm_cast_no_check (eq_refl (Some true)). Qed.
