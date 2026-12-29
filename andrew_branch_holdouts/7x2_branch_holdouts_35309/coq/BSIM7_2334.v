(* BSIM7_2334.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2334) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=693425502 ops=14110677 p=12 *)
Lemma bsim_2334_00 : ~ halts (TM_from_str "1RB1RF_0RC1RE_1LD0RA_0LE0RE_1RA0LC_1RC1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 14110693). vm_cast_no_check (eq_refl (Some false)). Qed.
