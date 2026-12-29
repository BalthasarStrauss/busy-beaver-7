(* BSIM7_12030.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12030) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4315118920275 ops=31941045 p=9 *)
Lemma bsim_12030_00 : halts (TM_from_str "1RB0RE_1LC---_1RF1LD_0RE0LG_1RF1RE_1LG1RA_0LC0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 31941061). vm_cast_no_check (eq_refl (Some true)). Qed.
