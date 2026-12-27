(* BSIM7_4101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83656199404566 ops=31709378 p=7 *)
Lemma bsim_4101_00 : halts (TM_from_str "1RB1LC_0RC1RE_0LD1RG_0RE0RC_1RF---_1LA0RB_1RF0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31709394). vm_cast_no_check (eq_refl (Some true)). Qed.
