(* BSIM7_11335.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11335) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965058748800 ops=46904773 p=8 *)
Lemma bsim_11335_00 : halts (TM_from_str "1RB---_0RC1RG_1RD0LE_0RE0RC_1LF0RA_1LC0LF_0LG1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46904789). vm_cast_no_check (eq_refl (Some true)). Qed.
