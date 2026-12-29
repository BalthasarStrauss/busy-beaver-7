(* BSIM7_2775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6127160710056 ops=23221208 p=12 *)
Lemma bsim_2775_00 : halts (TM_from_str "1RB0LF_0RC1RG_1RD0RG_0RE0RE_0LF---_1LA1LF_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23221224). vm_cast_no_check (eq_refl (Some true)). Qed.
