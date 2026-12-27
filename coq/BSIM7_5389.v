(* BSIM7_5389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61027426977449 ops=24807274 p=10 *)
Lemma bsim_5389_00 : halts (TM_from_str "1RB1RB_0RC1RG_1LD0RB_1LE0LC_1LF0LC_0LG---_0RA1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24807290). vm_cast_no_check (eq_refl (Some true)). Qed.
