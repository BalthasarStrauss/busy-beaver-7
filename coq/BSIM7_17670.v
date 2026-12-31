(* BSIM7_17670.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17670) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73232890771805 ops=24863256 p=10 *)
Lemma bsim_17670_00 : halts (TM_from_str "1RB0LG_0RC1RG_1LD0RB_1LE0LC_0LF0LC_0LG---_0RA1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24863272). vm_cast_no_check (eq_refl (Some true)). Qed.
