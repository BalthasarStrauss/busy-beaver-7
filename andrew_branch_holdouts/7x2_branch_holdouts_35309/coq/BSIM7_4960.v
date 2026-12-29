(* BSIM7_4960.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4960) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=329698407254238 ops=69803172 p=12 *)
Lemma bsim_4960_00 : halts (TM_from_str "1RB0LA_0LC1RD_1LF1LA_0RE0RG_0RC0LG_1RC---_1RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69803188). vm_cast_no_check (eq_refl (Some true)). Qed.
