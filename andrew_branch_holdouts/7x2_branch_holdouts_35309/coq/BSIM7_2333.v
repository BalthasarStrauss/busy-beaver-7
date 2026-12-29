(* BSIM7_2333.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2333) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=703097613 ops=14103201 p=11 *)
Lemma bsim_2333_00 : ~ halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RG---_0LF1LE") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 14103217). vm_cast_no_check (eq_refl (Some false)). Qed.
