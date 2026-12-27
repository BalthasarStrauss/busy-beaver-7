(* BSIM7_10376.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=365275950337767 ops=44225787 p=12 *)
Lemma bsim_10376_00 : halts (TM_from_str "1RB0RE_0RC0RG_1RD1RE_1RE0LD_1LF1RA_0LG1LD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44225803). vm_cast_no_check (eq_refl (Some true)). Qed.
