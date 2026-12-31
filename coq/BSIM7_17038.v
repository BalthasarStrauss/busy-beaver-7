(* BSIM7_17038.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17038) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17512080624 ops=23575826 p=10 *)
Lemma bsim_17038_00 : halts (TM_from_str "1RB0LF_1LC0LA_1RD1LC_1RE0LD_1RA1RF_0RE0LG_---0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23575842). vm_cast_no_check (eq_refl (Some true)). Qed.
