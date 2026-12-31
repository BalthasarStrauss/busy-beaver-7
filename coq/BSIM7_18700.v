(* BSIM7_18700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43891670793 ops=24298176 p=12 *)
Lemma bsim_18700_00 : halts (TM_from_str "1RB0LB_1LA1LC_1LD1RC_1RG1RE_1LF0RD_0RC1LE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24298192). vm_cast_no_check (eq_refl (Some true)). Qed.
