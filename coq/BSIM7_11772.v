(* BSIM7_11772.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11772) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21105932030740 ops=21590889 p=12 *)
Lemma bsim_11772_00 : halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0RC_1RF1RG_0RB1LF_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21590905). vm_cast_no_check (eq_refl (Some true)). Qed.
