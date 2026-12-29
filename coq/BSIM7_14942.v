(* BSIM7_14942.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14942) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=293824598257220 ops=21834381 p=7 *)
Lemma bsim_14942_00 : halts (TM_from_str "1RB0RF_1RC---_0RD1LD_1LE1RE_1LF1RG_1RC0LF_0RC0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21834397). vm_cast_no_check (eq_refl (Some true)). Qed.
