(* BSIM7_6628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=7398550618 ops=149041999 p=12 *)
Lemma bsim_6628_00 : ~ halts (TM_from_str "1RB1LE_1RC0RC_1RD0RB_1RE1RF_1LA0LE_0RG0RB_---1LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 149042015). vm_cast_no_check (eq_refl (Some false)). Qed.
