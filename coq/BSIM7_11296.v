(* BSIM7_11296.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11296) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186714157520019 ops=46821721 p=8 *)
Lemma bsim_11296_00 : halts (TM_from_str "1RB1RC_0RC1LE_1LD0RG_1RE---_1LA0LF_0LG0RE_1RA0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
