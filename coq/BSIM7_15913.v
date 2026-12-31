(* BSIM7_15913.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15913) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56550398611049 ops=27680269 p=10 *)
Lemma bsim_15913_00 : halts (TM_from_str "1RB---_1RC0LF_1RD1LC_1RE0RC_1LB0RG_1LB0LF_0RE1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27680285). vm_cast_no_check (eq_refl (Some true)). Qed.
