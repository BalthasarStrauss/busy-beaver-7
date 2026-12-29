(* BSIM7_14813.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34834476071 ops=25991934 p=9 *)
Lemma bsim_14813_00 : halts (TM_from_str "1RB1RD_0RC1RG_0RD0RC_1RE0LF_0RF0LE_0LG1RA_1LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25991950). vm_cast_no_check (eq_refl (Some true)). Qed.
