(* BSIM7_16514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43812980906979 ops=22113251 p=12 *)
Lemma bsim_16514_00 : halts (TM_from_str "1RB0RA_0LC0RD_1LD1LC_0LE1RA_0LF1LG_1RG0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22113267). vm_cast_no_check (eq_refl (Some true)). Qed.
