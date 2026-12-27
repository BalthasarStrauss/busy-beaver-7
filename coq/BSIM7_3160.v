(* BSIM7_3160.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3160) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77821073155728 ops=37936828 p=10 *)
Lemma bsim_3160_00 : halts (TM_from_str "1RB0RG_0RC1RC_1RD1RA_1RE0LC_1RF---_1LG1LF_0LB0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37936844). vm_cast_no_check (eq_refl (Some true)). Qed.
