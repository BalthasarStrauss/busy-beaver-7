(* BSIM7_9915.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9915) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46347004826896 ops=43320583 p=12 *)
Lemma bsim_9915_00 : halts (TM_from_str "1RB1LF_1RC---_0RD0LF_1RE1LD_1LA1RG_0LA0RC_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43320599). vm_cast_no_check (eq_refl (Some true)). Qed.
