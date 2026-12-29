(* BSIM7_12396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56480745228630 ops=38618441 p=12 *)
Lemma bsim_12396_00 : halts (TM_from_str "1RB0RE_1RC0RG_1RD1RE_0RE---_1LF1RA_0LG1LF_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38618457). vm_cast_no_check (eq_refl (Some true)). Qed.
