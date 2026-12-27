(* BSIM7_9728.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22588568283905 ops=42712832 p=12 *)
Lemma bsim_9728_00 : halts (TM_from_str "1RB0LF_1LC0RB_0RA0LD_0LE1LC_0LF1LG_1RG---_1RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42712848). vm_cast_no_check (eq_refl (Some true)). Qed.
