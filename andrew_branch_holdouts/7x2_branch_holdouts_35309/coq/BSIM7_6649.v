(* BSIM7_6649.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6649) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2443692025079853 ops=173481087 p=12 *)
Lemma bsim_6649_00 : halts (TM_from_str "1RB1LC_1LC1RE_1RD0LC_0LA0RA_1LD0RF_0RG---_1LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 173481103). vm_cast_no_check (eq_refl (Some true)). Qed.
