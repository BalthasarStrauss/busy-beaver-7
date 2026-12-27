(* BSIM7_6685.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368786122024 ops=23347268 p=8 *)
Lemma bsim_6685_00 : halts (TM_from_str "1RB1RG_1RC1LF_1RD1LE_1RE0RC_0LF0RA_1LD0LB_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23347284). vm_cast_no_check (eq_refl (Some true)). Qed.
