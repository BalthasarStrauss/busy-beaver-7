(* BSIM7_16803.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16803) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30209268392579 ops=22324772 p=8 *)
Lemma bsim_16803_00 : halts (TM_from_str "1RB0RA_1LC0RE_1LE0RD_1RA0LC_1LF1LC_1RG0RD_---1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22324788). vm_cast_no_check (eq_refl (Some true)). Qed.
