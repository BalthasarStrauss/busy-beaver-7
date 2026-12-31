(* BSIM7_16025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23456407503420 ops=27071849 p=11 *)
Lemma bsim_16025_00 : halts (TM_from_str "1RB0RE_1RC0RD_1LD---_1LG1RA_1LF1LA_1LG1LF_1RE0LG") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 27071865). vm_cast_no_check (eq_refl (Some true)). Qed.
