(* BSIM7_6381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2753822440676 ops=21050311 p=12 *)
Lemma bsim_6381_00 : halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1LE1LF_1RC0LD_0LG---_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21050327). vm_cast_no_check (eq_refl (Some true)). Qed.
