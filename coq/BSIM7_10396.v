(* BSIM7_10396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=191628194628330 ops=44383391 p=8 *)
Lemma bsim_10396_00 : halts (TM_from_str "1RB---_0RC1RB_1RD1LF_1LE1RG_1LC0LE_0RF1RE_0RB1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44383407). vm_cast_no_check (eq_refl (Some true)). Qed.
